//! The `integrate` operation: methods in order, the unevaluated integral
//! when none succeeds, and the guards an antiderivative needs.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Integer, NodeView, StandardDomain, Value,
};

use crate::build::{self, Builder};
use crate::dependence::Dependence;
use crate::field::{Field, ParameterField, RationalField, is_not_a_field};
use crate::polynomial::{self, Polynomial};
use crate::{cases, power_rule, rational, reading};

/// Whether `e` has a part whose derivative may need a guard: a logarithm,
/// a power with an exponent other than an integer, or another function
/// call (`arctan`, which has a cut off the real line). Sums, products,
/// integer powers, numbers, symbols, and root values never do.
fn may_need_guards(ctx: &Ctx<'_>, e: Expr, seen: &mut Vec<Expr>) -> Result<bool, Error> {
    if seen.contains(&e) {
        return Ok(false);
    }
    seen.push(e);
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let builtin = |b: verin_kernel::BuiltinFunction| function == b.id();
            let arithmetic = builtin(verin_kernel::BuiltinFunction::Add)
                || builtin(verin_kernel::BuiltinFunction::Exp)
                || builtin(verin_kernel::BuiltinFunction::Sin)
                || builtin(verin_kernel::BuiltinFunction::Cos)
                || builtin(verin_kernel::BuiltinFunction::Multiply)
                || (builtin(verin_kernel::BuiltinFunction::Power)
                    && matches!(ctx.view(arguments[1])?, NodeView::Integer(_)));
            if !arithmetic {
                let is_root = ctx
                    .registry()
                    .function_descriptor(function)
                    .is_some_and(|descriptor| descriptor.name == "root");
                return Ok(!is_root);
            }
            for &argument in arguments {
                if may_need_guards(ctx, argument, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        NodeView::Guarded { .. } | NodeView::Pending(_) | NodeView::Apply { .. } => Ok(true),
        _ => Ok(false),
    }
}

/// `method=` (names proposed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Method {
    /// Every method, in order.
    Automatic,
    /// Linearity and the power rule on each term as written.
    PowerRule,
    /// Rational functions: Hermite reduction and Rothstein–Trager.
    Hermite,
    Risch,
    /// Rubi's rules certified in Lean (OpenSymbolicRules), in order.
    Rubi,
    /// `auto` without Rubi: what Rubi's residual integrals and case
    /// branches fall back to (not a user-facing method).
    Algorithms,
}

pub(crate) const METHODS: &[&str] = &["auto", "power_rule", "hermite", "risch", "rubi"];

impl Method {
    fn parse(text: &str) -> Result<Method, Error> {
        Ok(match text {
            "auto" => Method::Automatic,
            "power_rule" => Method::PowerRule,
            "risch" => Method::Risch,
            "hermite" => Method::Hermite,
            "rubi" => Method::Rubi,
            _ => {
                return Err(crate::invalid(
                    "method",
                    format!(
                        "integrate has no method {text:?}; the methods are {}",
                        METHODS.join(", ")
                    ),
                ));
            }
        })
    }

    fn name(self) -> &'static str {
        match self {
            Self::Automatic | Self::Algorithms => "auto",
            Self::PowerRule => "power_rule",
            Self::Risch => "risch",
            Self::Hermite => "hermite",
            Self::Rubi => "rubi",
        }
    }

    fn power_rule(self) -> bool {
        matches!(
            self,
            Method::Automatic | Method::Algorithms | Method::PowerRule
        )
    }

    fn rational(self) -> bool {
        matches!(
            self,
            Method::Automatic | Method::Algorithms | Method::Hermite | Method::Risch
        )
    }
}

/// Dispatch indefinite or definite integration.
pub(crate) fn integrate_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [
            Value::Expr(body),
            variable @ (Value::Expr(_) | Value::List(_)),
            Value::Text(method),
            over,
        ] if !matches!(over, Value::Nothing) => {
            Method::parse(method)?;
            let variable = crate::definite::bound_argument(ctx, variable)?;
            crate::definite::integrate(ctx, *body, variable, method, over).map(Value::Expr)
        }
        _ => integrate_at_depth(ctx, arguments, crate::rubi::SEARCH_DEPTH),
    }
}

pub(crate) fn integrate_at_depth(
    ctx: &Ctx<'_>,
    arguments: &[Value],
    rubi_depth: Option<u32>,
) -> Result<Value, Error> {
    // Keep the dispatcher's input list intact for recording. The typed
    // indefinite call includes `over = Nothing`; older calls omit it.
    let (expression, variable, method) = match arguments {
        [
            Value::Expr(expression),
            Value::Expr(variable),
            Value::Text(method),
        ]
        | [
            Value::Expr(expression),
            Value::Expr(variable),
            Value::Text(method),
            Value::Nothing,
        ] => (expression, variable, method),
        _ => {
            return Err(crate::invalid(
                "expression",
                "integrate takes an expression, a variable, and a method",
            ));
        }
    };
    let method = Method::parse(method)?;
    let variable = variable_argument(ctx, *variable)?;
    let (value, guards) = match ctx.view(*expression)? {
        NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
        _ => (*expression, Vec::new()),
    };
    let value = ctx.force(value)?;
    let integrator = Integrator {
        ctx,
        variable,
        method,
        rubi_depth,
        citations: Default::default(),
        partial_guards: Some(&guards),
    };
    let result = integrator.integrate(value, 0)?;
    // An explicit Rubi result is tied to the cited rule and its conditions.
    // Removing a guard would change that theorem's statement.
    let mut result = if method == Method::Rubi {
        result
    } else {
        integrator.recheck_disequalities(value, result)?
    };
    let parameters = parameter_domain(ctx, variable, value, result)?;
    if !guards.is_empty() || !parameters.is_empty() {
        let guards = [guards.as_slice(), parameters.as_slice()].concat();
        result = ctx.guarded(result, &guards)?;
    }
    if ctx.recording() {
        if matches!(method, Method::Automatic | Method::Risch)
            && let NodeView::Call {
                function,
                arguments: &[f, x],
            } = ctx.view(result)?
            && Some(function) == ctx.registry().function("integral")
            && f == *expression
            && x == variable
            && let Some(payload) = crate::risch::obstruction(&integrator.builder(vec![])?, f)?
        {
            crate::certificates::negative(ctx, arguments, result, payload)?;
        }
        let citations = integrator.citations.borrow();
        crate::certificates::record(
            ctx,
            arguments,
            *expression,
            variable,
            result,
            &citations,
            method == Method::Rubi,
        )?;
    }
    Ok(Value::Expr(result))
}

fn variable_argument(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    match ctx.view(e)? {
        NodeView::Symbol(_) | NodeView::Apply { .. } => Ok(e),
        _ => Err(crate::invalid(
            "variable",
            "integrate integrates with respect to a symbol, such as Symbol(\"x\")",
        )),
    }
}

pub(crate) struct Integrator<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variable: Expr,
    pub(crate) method: Method,
    pub(crate) rubi_depth: Option<u32>,
    /// The OSR rules `method="rubi"` applied, for the certificate.
    pub(crate) citations: std::cell::RefCell<Vec<crate::rubi::Citation>>,
    /// Only the public, outer integration can publish unfinished work.
    pub(crate) partial_guards: Option<&'c [Expr]>,
}

/// How deep special cases of special cases go before the rest stays
/// unevaluated.
pub(crate) const DEEPEST_CASE: u32 = 3;

struct RemainderSearch {
    algebraic: bool,
    rubi_coordinates: bool,
}

impl Integrator<'_, '_> {
    /// The antiderivative, or the unevaluated integral, or a sum of both.
    pub(crate) fn integrate(&self, e: Expr, depth: u32) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let has_units = verin_rewriting::unit_hooks::has_slots(ctx, e)?
            || verin_rewriting::unit_hooks::has_slots(ctx, self.variable)?;
        let solution = if depth == 0
            && !has_units
            && self.partial_guards.is_some()
            && self.method.power_rule()
            && ctx.run().limits().time_limit.is_some()
            && let NodeView::Call {
                function,
                arguments,
            } = ctx.view(e)?
            && function == verin_kernel::BuiltinFunction::Add.id()
        {
            self.solve_with_early_progress(e, arguments)
        } else {
            self.solve(e, depth)
        };
        match solution {
            Ok(Some(result)) => {
                match verin_rewriting::unit_hooks::check_calculus(ctx, e, self.variable, result, 1)
                {
                    Ok(()) => Ok(result),
                    Err(error)
                        if has_units && verin_rewriting::unit_hooks::is_dimension_error(&error) =>
                    {
                        self.unevaluated(e)
                    }
                    Err(error) => Err(error),
                }
            }
            Ok(None) => self.unevaluated(e),
            Err(error) if has_units && verin_rewriting::unit_hooks::is_dimension_error(&error) => {
                if self.method.power_rule() {
                    let mut dependence = Dependence::new(self.variable);
                    if let Some(result) = power_rule::integrate(self, &mut dependence, e)? {
                        verin_rewriting::unit_hooks::check_calculus(
                            ctx,
                            e,
                            self.variable,
                            result,
                            1,
                        )?;
                        return Ok(result);
                    }
                }
                self.unevaluated(e)
            }
            Err(error) => Err(error),
        }
    }

    // A whole-sum rational or Risch attempt can stop before the usual
    // termwise pass. Save cheap terms first under a deadline, without
    // changing the method or result of a call that does finish.
    fn solve_with_early_progress(
        &self,
        input: Expr,
        terms: &[Expr],
    ) -> Result<Option<Expr>, Error> {
        let mut known = Vec::new();
        let mut rest = Vec::new();
        let mut dependence = Dependence::new(self.variable);
        let builder = self.builder(Vec::new())?;
        for (index, &term) in terms.iter().enumerate() {
            let cheap = (|| {
                self.ctx.check()?;
                if !dependence.mentions(self.ctx, term)? {
                    return builder.multiply(&[term, self.variable]).map(Some);
                }
                power_rule::integrate(self, &mut dependence, term)
            })();
            match cheap {
                Ok(Some(value)) => known.push(value),
                Ok(None) => rest.push(term),
                Err(error) => {
                    return Err(self.partial(
                        0,
                        input,
                        error,
                        &known,
                        [&rest, &terms[index..], &[]],
                    ));
                }
            }
        }
        self.solve(input, 0)
            .map_err(|error| self.partial(0, input, error, &known, [&rest, &[], &[]]))
    }

    pub(crate) fn unevaluated(&self, e: Expr) -> Result<Expr, Error> {
        crate::function::unevaluated(self.ctx, e, self.variable)
    }

    pub(crate) fn builder(&self, parameters: Vec<Expr>) -> Result<Builder<'_, '_>, Error> {
        let mut real = self.is_real(self.variable)?;
        for &parameter in &parameters {
            real &= self.is_real(parameter)?;
        }
        Ok(Builder {
            ctx: self.ctx,
            variable: self.variable,
            parameters,
            real,
        })
    }

    pub(crate) fn is_real(&self, e: Expr) -> Result<bool, Error> {
        Ok(self
            .ctx
            .facts(e)?
            .domain
            .standard
            .contains(StandardDomain::REALS))
    }

    pub(crate) fn solve(&self, e: Expr, depth: u32) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx;
        if self.method == Method::Rubi {
            return self.by_rubi(e);
        }
        let mut dependence = Dependence::new(self.variable);
        let builder = self.builder(Vec::new())?;
        if !dependence.mentions(ctx, e)? {
            return Ok(Some(builder.multiply(&[e, self.variable])?));
        }
        if self.method.rational()
            && let Some(parameters) = reading::parameters(ctx, &mut dependence, e)?
            && let Some(result) = self.rational(e, &dependence, parameters, depth, true)?
        {
            // A case left unevaluated: Rubi on the input, as `method="rubi"`
            // would run it, may complete it.
            if self.method == Method::Automatic
                && depth == 0
                && !verin_rewriting::is_complete(ctx, result)?
                && let (Some(found), _) =
                    self.rubi_fallback(e, crate::rubi::MOST_STEPS, crate::rubi::Coordinates::Last)?
            {
                return Ok(Some(found));
            }
            return Ok(Some(result));
        }
        let risch = matches!(
            self.method,
            Method::Automatic | Method::Algorithms | Method::Risch
        );
        if risch && let Some(answer) = crate::risch::integrate(self, e)? {
            return Ok(Some(answer));
        }
        // Term by term.
        let terms: Vec<Expr> = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == verin_kernel::BuiltinFunction::Add.id() => arguments.to_vec(),
            _ => vec![e],
        };
        let mut known = Vec::new();
        let mut rational_terms = Vec::new();
        let mut unknown = Vec::new();
        let split = terms.len() > 1;
        // Publish only completed terms. A term that stops mid-method and
        // terms deferred to the rational or Rubi passes remain in the sum
        // inside the diagnostic marker.
        for (index, &term) in terms.iter().enumerate() {
            let attempt = (|| {
                if !dependence.mentions(ctx, term)? {
                    known.push(builder.multiply(&[term, self.variable])?);
                } else if self.method.power_rule()
                    && let Some(result) = power_rule::integrate(self, &mut dependence, term)?
                {
                    known.push(result);
                } else if self.method.rational()
                    && reading::parameters(ctx, &mut dependence, term)?.is_some()
                {
                    rational_terms.push(term);
                } else if split
                    && risch
                    && let Some(answer) = crate::risch::integrate(self, term)?
                {
                    known.push(answer);
                } else {
                    unknown.push(term);
                }
                Ok(())
            })();
            if let Err(error) = attempt {
                return Err(self.partial(
                    depth,
                    e,
                    error,
                    &known,
                    [&terms[index..], &rational_terms, &unknown],
                ));
            }
        }
        if !rational_terms.is_empty() {
            let attempt = (|| {
                let sum = builder.add(&rational_terms)?;
                let parameters =
                    reading::parameters(ctx, &mut dependence, sum)?.unwrap_or_default();
                self.rational(sum, &dependence, parameters, depth, false)
            })();
            match attempt {
                Ok(Some(result)) => known.push(result),
                Ok(None) => unknown.extend(rational_terms),
                Err(error) => {
                    return Err(self.partial(
                        depth,
                        e,
                        error,
                        &known,
                        [&rational_terms, &unknown, &[]],
                    ));
                }
            }
        }
        if !unknown.is_empty() {
            // A lone radical remainder can go straight to checked
            // coordinate or recurrence solvers, unless Rubi has a direct
            // route. For sums Rubi still gets the combined remainder first.
            let mut algebraic_tried = false;
            if self.method == Method::Automatic
                && let [term] = unknown.as_slice()
            {
                match crate::algebraic::integrate_early(self, *term, depth) {
                    Ok(crate::algebraic::Early::Found(found)) => {
                        known.push(found);
                        return builder.add(&known).map(Some);
                    }
                    Ok(crate::algebraic::Early::NoAnswer) => algebraic_tried = true,
                    Ok(crate::algebraic::Early::Defer) => {}
                    Err(error) => {
                        return Err(self.partial(depth, e, error, &known, [&unknown, &[], &[]]));
                    }
                }
            }
            let attempt = (|| {
                let rest = builder.add(&unknown)?;
                Ok((
                    rest,
                    self.rubi_fallback(
                        rest,
                        crate::rubi::MOST_STEPS_AFTER_ALGORITHMS,
                        crate::rubi::Coordinates::Never,
                    )?,
                ))
            })();
            match attempt {
                Ok((_, (Some(found), _))) => known.push(found),
                Ok((rest, (None, starved))) => {
                    // Rubi with coordinate changes in its residuals comes
                    // last, after either the full-budget search below or
                    // the remainder's own changes of coordinates.
                    let retry = depth == 0 && starved;
                    let mut known_before = known.clone();
                    let finished = self.finish_remainder(
                        depth,
                        e,
                        rest,
                        &unknown,
                        known,
                        RemainderSearch {
                            algebraic: !algebraic_tried,
                            rubi_coordinates: !retry,
                        },
                    )?;
                    // Nothing solved the input at all, and the quick search
                    // ran out of budget: this is Rubi on the input, so give
                    // it the budget of `method="rubi"` and `auto` completes
                    // what Rubi alone would.
                    let partial = match finished {
                        Some(value) => !verin_rewriting::is_complete(ctx, value)?,
                        None => true,
                    };
                    if partial && retry {
                        let rubi = self
                            .rubi_fallback(
                                rest,
                                crate::rubi::MOST_STEPS,
                                crate::rubi::Coordinates::Last,
                            )?
                            .0;
                        if let Some(found) = rubi {
                            known_before.push(found);
                            return builder.add(&known_before).map(Some);
                        }
                        let mut left = vec![rest];
                        self.by_general_tower(depth, e, &mut left, &mut known_before)?;
                        if left.is_empty() {
                            return builder.add(&known_before).map(Some);
                        }
                    }
                    return Ok(finished);
                }
                Err(error) => {
                    return Err(self.partial(depth, e, error, &known, [&unknown, &[], &[]]));
                }
            }
        }
        if known.is_empty() {
            return Ok(None);
        }
        builder.add(&known).map(Some)
    }

    /// Radicals rationalized, affine parts, pullbacks: the changes of
    /// coordinates tried last, possibly partial.
    pub(crate) fn change_coordinates(&self, term: Expr, cases: u32) -> Result<Option<Expr>, Error> {
        self.change_coordinates_with(term, true, cases)
    }

    /// `algebraic`: whether the radical charts that need no case split are
    /// still untried; those that do come here in any case.
    fn change_coordinates_with(
        &self,
        term: Expr,
        algebraic: bool,
        cases: u32,
    ) -> Result<Option<Expr>, Error> {
        let charts = if algebraic {
            crate::algebraic::Charts::Every
        } else {
            crate::algebraic::Charts::Split
        };
        if let Some(answer) = crate::algebraic::integrate(self, term, cases, charts)? {
            return Ok(Some(answer));
        }
        if let Some(answer) = crate::affine_parts::integrate(self, term)? {
            return Ok(Some(answer));
        }
        crate::pullback::integrate(self, term)
    }

    /// Last resort: leave the already successful algorithm and OSR
    /// paths free of the coordinate search and its error handling.
    #[cold]
    #[inline(never)]
    fn finish_remainder(
        &self,
        depth: u32,
        input: Expr,
        rest: Expr,
        unknown: &[Expr],
        mut known: Vec<Expr>,
        search: RemainderSearch,
    ) -> Result<Option<Expr>, Error> {
        let builder = self.builder(Vec::new())?;
        if self.method == Method::Automatic {
            let mut remaining = Vec::new();
            for (index, &term) in unknown.iter().enumerate() {
                let attempt = (|| {
                    let changed = self.change_coordinates_with(term, search.algebraic, depth)?;
                    if let Some(answer) = changed
                        && verin_rewriting::is_complete(self.ctx, answer)?
                    {
                        return Ok(Some(answer));
                    }
                    if !search.rubi_coordinates {
                        return Ok(changed);
                    }
                    // Rubi again, now with these changes of coordinates
                    // for its residuals; a partial answer above stays the
                    // fallback.
                    Ok(self
                        .rubi_fallback(
                            term,
                            crate::rubi::MOST_STEPS_AFTER_ALGORITHMS,
                            crate::rubi::Coordinates::Only,
                        )?
                        .0
                        .or(changed))
                })();
                match attempt {
                    Ok(Some(found)) => known.push(found),
                    Ok(None) => remaining.push(term),
                    Err(error) => {
                        return Err(self.partial(
                            depth,
                            input,
                            error,
                            &known,
                            [&remaining, &unknown[index..], &[]],
                        ));
                    }
                }
            }
            // With a retry, the caller runs Rubi before the general tower.
            if search.rubi_coordinates {
                self.by_general_tower(depth, input, &mut remaining, &mut known)?;
            }
            if !known.is_empty() && !remaining.is_empty() {
                known.push(self.unevaluated(builder.add(&remaining)?)?);
            }
        } else {
            let mut remaining = vec![rest];
            if self.method == Method::Risch {
                remaining = unknown.to_vec();
                self.by_general_tower(depth, input, &mut remaining, &mut known)?;
            }
            if !known.is_empty() && !remaining.is_empty() {
                known.push(self.unevaluated(builder.add(&remaining)?)?);
            }
        }
        if known.is_empty() {
            Ok(None)
        } else {
            builder.add(&known).map(Some)
        }
    }

    /// The tower algorithm for what every other method left, and then
    /// Trager's algorithm for algebraic functions.
    fn by_general_tower(
        &self,
        depth: u32,
        input: Expr,
        remaining: &mut Vec<Expr>,
        known: &mut Vec<Expr>,
    ) -> Result<(), Error> {
        crate::risch::integrate_terms(self, depth, remaining, known)
            .and_then(|()| match self.method {
                Method::Automatic => {
                    crate::algebraic_function::integrate_terms(self, remaining, known)
                }
                _ => Ok(()),
            })
            .map_err(|error| self.partial(depth, input, error, known, [&*remaining, &[], &[]]))
    }

    fn partial(
        &self,
        depth: u32,
        input: Expr,
        error: Error,
        known: &[Expr],
        rest: [&[Expr]; 3],
    ) -> Error {
        let Some(guards) = self.partial_guards else {
            return error;
        };
        if depth != 0 || known.is_empty() || rest.iter().all(|terms| terms.is_empty()) {
            return error;
        }
        verin_incomplete::publish_partial(self.ctx, error, |ctx, reason| {
            use verin_kernel::BuiltinFunction::Add;
            // A generic diagnostic has no quantity dimension. Do not insert
            // it in a dimension-checked sum of quantities.
            if verin_rewriting::unit_hooks::has_slots(ctx, input)?
                || verin_rewriting::unit_hooks::has_slots(ctx, self.variable)?
            {
                return Err(crate::internal(
                    "partial integration of quantities needs a dimensioned diagnostic",
                ));
            }
            let rest: Vec<_> = rest.into_iter().flatten().copied().collect();
            let integrand = ctx.construct_builtin(Add, &rest)?;
            let method = verin_incomplete::text(ctx, self.method.name())?;
            let part = verin_incomplete::build(
                ctx,
                reason,
                "integrate",
                &[integrand, self.variable, method],
            )?;
            let mut terms = known.to_vec();
            terms.push(part);
            let result = ctx.construct_builtin(Add, &terms)?;
            let result = ctx.guarded(result, guards)?;
            Ok((result, part))
        })
    }

    /// `method="rubi"`: Rubi's certified rules, the theorems they cite
    /// recorded for the certificate.
    fn by_rubi(&self, e: Expr) -> Result<Option<Expr>, Error> {
        let rubi = crate::rubi::Rubi::new(
            self,
            crate::rubi::MOST_STEPS,
            crate::rubi::Coordinates::Last,
        )?;
        let found = rubi.search(e)?;
        let found = match found {
            Some(value) => Some(self.with_derivative_guards(value)?),
            None => None,
        };
        if found.is_some() {
            self.citations.borrow_mut().extend(rubi.citations.take());
        }
        Ok(found)
    }

    /// For `auto`: Rubi's complete answer for what the algorithms left
    /// unevaluated within `steps` rule applications, or `None`; and whether
    /// the budget cut the search short.
    fn rubi_fallback(
        &self,
        e: Expr,
        steps: u32,
        coordinates: crate::rubi::Coordinates,
    ) -> Result<(Option<Expr>, bool), Error> {
        if self.method != Method::Automatic {
            return Ok((None, false));
        }
        let rubi = crate::rubi::Rubi::new(self, steps, coordinates)?;
        let found = rubi.search(e)?;
        let Some(found) = found else {
            return Ok((None, rubi.starved()));
        };
        if !verin_rewriting::is_complete(self.ctx, found)? {
            return Ok((None, rubi.starved()));
        }
        self.citations.borrow_mut().extend(rubi.citations.take());
        Ok((Some(self.with_derivative_guards(found)?), false))
    }

    /// A rational function of the variable.
    pub(crate) fn rational(
        &self,
        e: Expr,
        dependence: &Dependence,
        parameters: Vec<Expr>,
        depth: u32,
        whole_input: bool,
    ) -> Result<Option<Expr>, Error> {
        let Some(result) =
            self.rational_unrestricted(e, dependence, parameters, depth, whole_input)?
        else {
            return Ok(None);
        };
        let guards = verin_core_functions::generator_guards(self.ctx, &[e], &[result])?;
        Ok(Some(self.ctx.guarded(result, &guards)?))
    }

    fn rational_unrestricted(
        &self,
        e: Expr,
        dependence: &Dependence,
        parameters: Vec<Expr>,
        depth: u32,
        whole_input: bool,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx;
        let field = ParameterField::new(ctx, parameters.len());
        let fraction = reading::read(&field, dependence, &parameters, e)?;
        if parameters.is_empty() {
            let rationals = RationalField { ctx };
            let to_rational = |p: &Polynomial<_>| {
                polynomial::map(&field, &rationals, p, |c| {
                    field
                        .as_rational(c)
                        .ok_or_else(|| crate::internal("a constant coefficient was expected"))
                })
            };
            let numerator = to_rational(&fraction.numerator)?;
            let denominator = to_rational(&fraction.denominator)?;
            let bounded = whole_input
                && depth == 0
                && self.partial_guards.is_some()
                && ctx.run().limits().time_limit.is_some();
            let mut checkpoint = None;
            let outcome = (|| {
                let result = rational::integrate_observing(
                    &rationals,
                    &numerator,
                    &denominator,
                    bounded.then_some(&mut checkpoint),
                )?;
                let builder = self.builder(Vec::new())?;
                match build::antiderivative(&rationals, &builder, &result)? {
                    Some(value) => self.with_derivative_guards(value).map(Some),
                    None => Ok(None),
                }
            })();
            return outcome.map_err(|error| match checkpoint {
                Some(checkpoint) => self.rational_partial(e, error, &checkpoint),
                None => error,
            });
        }
        if fraction.denominator.is_zero() {
            return Ok(None);
        }
        let quadratic = fraction.denominator.degree() == Some(2)
            && fraction.numerator.degree_or_zero() <= 6
            && parameters.len() <= 8
            // The unshifted quadratics with a small parameter field
            // already have a compact split in the logarithmic algorithm.
            && (parameters.len() > 3 || !field.is_zero(&fraction.denominator.coefficient(&field, 1)))
            && self.is_real(self.variable)?;
        let by_quadratic = |field: &ParameterField<'_, '_>| -> Result<Option<Expr>, Error> {
            let builder = self.builder(parameters.clone())?;
            if !builder.real {
                return Ok(None);
            }
            rational::quadratic::integrate(self, &builder, field, e, &fraction)
        };
        if self.method == Method::Automatic
            && quadratic
            && let Some(value) = by_quadratic(&field)?
        {
            return Ok(Some(value));
        }
        let generic = self.rational_generic(e, &field, &fraction, parameters.clone(), depth)?;
        // The algorithms behind Rubi's residuals and radical charts keep the
        // logarithmic algorithm's answer, and use the quadratic case split
        // only where that answer is incomplete.
        if self.method == Method::Algorithms
            && quadratic
            && match generic {
                Some(value) => !verin_rewriting::is_complete(ctx, value)?,
                None => true,
            }
        {
            let field = ParameterField::new(ctx, parameters.len());
            if let Some(value) = by_quadratic(&field)?
                && verin_rewriting::is_complete(ctx, value)?
            {
                return Ok(Some(value));
            }
        }
        // Only where the answer is incomplete: a denominator over ℚ by
        // linearity in the numerator, then a binomial factor `xⁿ + c` with
        // `n ≥ 3` over the parameters by a scaled coordinate.
        if matches!(self.method, Method::Algorithms | Method::Automatic)
            && match generic {
                Some(value) => !verin_rewriting::is_complete(ctx, value)?,
                None => true,
            }
        {
            let builder = self.builder(parameters.clone())?;
            if let Some(value) = rational::binomial::numeric_denominator(self, &builder, &fraction)?
            {
                let lead = fraction.denominator.leading_coefficient(&field);
                let mut conditions = vec![lead.numerator, lead.denominator];
                conditions.retain(|p| p.total_degree().unwrap_or(0) > 0);
                let value = self.with_derivative_guards(value)?;
                let value = cases::split(self, &builder, e, value, &conditions, depth)?;
                if verin_rewriting::is_complete(ctx, value)? {
                    return Ok(Some(value));
                }
            }
            if let Some(value) =
                rational::binomial::integrate(self, e, &fraction, &parameters, depth)?
            {
                return Ok(Some(value));
            }
        }
        Ok(generic)
    }

    /// The logarithmic algorithm over the parameters, split on every
    /// condition it inverted.
    pub(crate) fn rational_generic(
        &self,
        e: Expr,
        field: &ParameterField<'_, '_>,
        fraction: &reading::Fraction,
        parameters: Vec<Expr>,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        field.recording.set(true);
        let result = match rational::integrate(field, &fraction.numerator, &fraction.denominator) {
            Ok(result) => result,
            Err(error) if is_not_a_field(&error) => return Ok(None),
            Err(error) => return Err(error),
        };
        let builder = self.builder(parameters)?;
        let generic = match build::antiderivative(field, &builder, &result) {
            Ok(Some(value)) => self.with_derivative_guards(value)?,
            Ok(None) => return Ok(None),
            Err(error) if is_not_a_field(&error) => return Ok(None),
            Err(error) => return Err(error),
        };
        field.recording.set(false);
        let conditions = field.conditions.borrow().clone();
        cases::split(self, &builder, e, generic, &conditions, depth).map(Some)
    }

    fn rational_partial(
        &self,
        input: Expr,
        error: Error,
        checkpoint: &rational::Checkpoint<verin_kernel::Rational>,
    ) -> Error {
        let Some(guards) = self.partial_guards else {
            return error;
        };
        verin_incomplete::publish_partial(self.ctx, error, |ctx, reason| {
            if verin_rewriting::unit_hooks::has_slots(ctx, input)?
                || verin_rewriting::unit_hooks::has_slots(ctx, self.variable)?
            {
                return Err(crate::internal("the checkpoint has no quantity dimension"));
            }
            let field = RationalField { ctx };
            let builder = Builder {
                ctx,
                variable: self.variable,
                parameters: Vec::new(),
                real: false, // Only polynomial expressions are built here.
            };
            let fraction = |(a, b): &polynomial::Pair<_>| {
                builder.divide(
                    build::polynomial(&field, &builder, a, self.variable)?,
                    build::polynomial(&field, &builder, b, self.variable)?,
                )
            };
            let known = fraction(&checkpoint.known)?;
            let remaining = fraction(&checkpoint.remaining)?;
            let method = verin_incomplete::text(ctx, self.method.name())?;
            let part = verin_incomplete::build(
                ctx,
                reason,
                "integrate",
                &[remaining, self.variable, method],
            )?;
            Ok((ctx.guarded(builder.add(&[known, part])?, guards)?, part))
        })
    }

    /// A new candidate is admitted only after the independent derivative
    /// checker confirms it, without turning sampled evidence into a proof.
    pub(crate) fn checked_candidate(&self, input: Expr, result: Expr) -> Result<bool, Error> {
        self.candidate_passes(&[Value::Expr(input), Value::Expr(self.variable)], result)
    }

    /// The same without an exact comparison that would take long. The check
    /// at points remains.
    pub(crate) fn checked_soon(&self, input: Expr, result: Expr) -> Result<bool, Error> {
        let inputs = [
            Value::Expr(input),
            Value::Expr(self.variable),
            Value::Nothing,
            Value::Nothing,
            Value::Text("candidate".into()),
        ];
        self.candidate_passes(&inputs, result)
    }

    fn candidate_passes(&self, inputs: &[Value], result: Expr) -> Result<bool, Error> {
        use verin_kernel::{ErrorKind, EvidenceLevel};
        let ctx = self.ctx;
        let Some(operation) = ctx.operation("integrate") else {
            return Ok(false);
        };
        let Some(check) = ctx.registry().checkers(operation).first() else {
            return Ok(false);
        };
        match check(ctx, inputs, &Value::Expr(result)) {
            Ok(level) => Ok(level <= EvidenceLevel::NumericallyChecked),
            Err(error) if matches!(error.kind, ErrorKind::ClaimRefuted { .. }) => Ok(false),
            Err(error) => Err(error),
        }
    }

    /// A change of variables or a residual integration can leave holes
    /// where a temporary divisor vanished. Remove a disequality involving
    /// the variable only when the guarded derivative of the final formula
    /// itself gives back the input exactly. Keep parameter restrictions,
    /// branch inequalities, and every condition the derivative still needs.
    fn recheck_disequalities(&self, input: Expr, result: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let NodeView::Guarded { value, conditions } = ctx.view(result)? else {
            return Ok(result);
        };
        let mut dep = Dependence::new(self.variable);
        let mut needed = Vec::new();
        for &condition in conditions {
            if matches!(ctx.view(condition)?, NodeView::Call { function, .. }
                if function == BuiltinFunction::NotEqual.id())
                && dep.mentions(ctx, condition)?
            {
                continue;
            }
            needed.push(condition);
        }
        if needed.len() == conditions.len() || !verin_rewriting::is_complete(ctx, value)? {
            return Ok(result);
        }
        let derivative = ctx.call_named(
            "derivative",
            &[
                Value::Expr(value),
                Value::Expr(self.variable),
                Value::Integer(Integer::ONE),
            ],
        )?;
        let Value::Expr(derivative) = derivative else {
            return Ok(result);
        };
        let (differentiated, required) = match ctx.view(derivative)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (derivative, &[][..]),
        };
        if differentiated != input {
            return Ok(result);
        }
        needed.extend_from_slice(required);
        ctx.guarded(value, &needed)
    }

    /// `value` with every guard its derivative needs (branch cuts, roots'
    /// zeros): the claim `value′ = integrand` holds where they do.
    pub(crate) fn with_derivative_guards(&self, value: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        if !may_need_guards(ctx, value, &mut Vec::new())? {
            return Ok(value);
        }
        let derivative = ctx.call_named(
            "derivative",
            &[
                Value::Expr(value),
                Value::Expr(self.variable),
                Value::Integer(Integer::ONE),
            ],
        )?;
        let Value::Expr(derivative) = derivative else {
            return Ok(value);
        };
        match ctx.view(derivative)? {
            NodeView::Guarded { conditions, .. } => ctx.guarded(value, conditions),
            _ => Ok(value),
        }
    }
}

/// Where the integrand is undefined at every value of the variable, so
/// is the integral: the conditions on the parameters that `result`
/// doesn't show. Methods that read coefficients as numbers of a field
/// rely on this (see [`crate::DOMAIN_IS_ATTACHED`]), also for the solved
/// terms of an integral that is otherwise left.
pub(crate) fn parameter_domain(
    ctx: &Ctx<'_>,
    variable: Expr,
    integrand: Expr,
    result: Expr,
) -> Result<Vec<Expr>, Error> {
    if !ctx
        .stored_facts(integrand)?
        .bits
        .contains(FactBits::HAS_PARTIAL)
    {
        return Ok(Vec::new());
    }
    let mut shown = vec![result];
    left_integrands(ctx, result, &mut shown)?;
    let mut dependence = Dependence::new(variable);
    let mut conditions = Vec::new();
    for condition in verin_core_functions::generator_guards(ctx, &[integrand], &shown)? {
        if !dependence.mentions(ctx, condition)? {
            conditions.push(condition);
        }
    }
    Ok(conditions)
}

/// Adds the integrands of the integrals left in `result`. Only terms and
/// factors count: a branch of a `Piecewise` shows its domain only where
/// the branch is taken.
fn left_integrands(ctx: &Ctx<'_>, result: Expr, shown: &mut Vec<Expr>) -> Result<(), Error> {
    let integral = ctx.registry().function(crate::INTEGRAL);
    let mut pending = vec![result];
    while let Some(part) = pending.pop() {
        ctx.check()?;
        match ctx.view(part)? {
            NodeView::Guarded { value, .. } => pending.push(value),
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Add.id()
                    || function == BuiltinFunction::Multiply.id()
                {
                    pending.extend_from_slice(arguments);
                } else if Some(function) == integral
                    && let &[integrand, _] = arguments
                {
                    shown.push(integrand);
                }
            }
            _ => {}
        }
    }
    Ok(())
}
