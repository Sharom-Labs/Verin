//! The `solve` operation: reading the input, choosing a method, and the
//! unsolved case where no method applies.

use std::cell::RefCell;

use verin_kernel::{Ctx, Error, Expr, NodeView, Truth, Value};

use crate::build::{self, mentions};
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};
use crate::{domain, equations, groebner, inverse, linear, rational, univariate};

/// `method=` (`"auto"`, `"gauss"`, and `"groebner"` approved; the rest
/// proposed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Method {
    Automatic,
    Gauss,
    Groebner,
    Polynomial,
    Inverse,
}

pub(crate) const METHODS: &[&str] = &["auto", "gauss", "groebner", "polynomial", "inverse"];

impl Method {
    fn parse(text: &str) -> Result<Method, Error> {
        Ok(match text {
            "auto" => Method::Automatic,
            "gauss" => Method::Gauss,
            "groebner" => Method::Groebner,
            "polynomial" => Method::Polynomial,
            "inverse" => Method::Inverse,
            _ => {
                return Err(crate::invalid(
                    "method",
                    format!(
                        "solve has no method {text:?}; the methods are {}",
                        METHODS.join(", ")
                    ),
                ));
            }
        })
    }

    pub(crate) fn allows(self, method: Method) -> bool {
        self == Method::Automatic || self == method
    }
}

/// `solve(expression, unknowns, method)`.
pub(crate) fn solve_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [
        Value::Expr(expression),
        Value::List(unknowns),
        Value::Text(method),
    ] = arguments
    else {
        return Err(crate::invalid(
            "expression",
            "solve takes equations, a list of unknowns, and a method",
        ));
    };
    let method = Method::parse(method)?;
    let input = equations::read(ctx, *expression)?;
    let unknowns = unknown_arguments(ctx, unknowns, &input.forms)?;
    let solver = Solver {
        ctx,
        method,
        definedness: RefCell::new(Vec::new()),
    };
    // The methods use the laws of a field on the equations' parts
    // (`x + 1 - x` is `1`), which fail where a part may be infinite (a
    // symbol in `ExtendedReals`, an infinity): the problem stays unsolved.
    let mut infinite = false;
    for &form in &input.forms {
        infinite = infinite || ctx.may_be_infinite(form)?;
    }
    let cases = if infinite {
        let unsolved = crate::function::unsolved(ctx, &input.equations, &unknowns)?;
        value::always(ctx, unsolved)?
    } else {
        solver.solve(&input.forms, &unknowns, 0)?
    };
    let mut result = value::solution(ctx, &input.equations, &unknowns, &cases)?;
    let mut guards = input.guards;
    for condition in solver.definedness.take() {
        if !guards.contains(&condition) {
            guards.push(condition);
        }
    }
    if !guards.is_empty() {
        result = ctx.guarded(result, &guards)?;
    }
    if ctx.recording() {
        crate::certificates::record(ctx, arguments, result)?;
    }
    Ok(Value::Expr(result))
}

fn unknown_arguments(
    ctx: &Ctx<'_>,
    unknowns: &[Value],
    forms: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let mut result: Vec<Expr> = Vec::new();
    for unknown in unknowns {
        let Value::Expr(unknown) = unknown else {
            return Err(crate::invalid("unknowns", "the unknowns must be symbols"));
        };
        if !matches!(ctx.view(*unknown)?, NodeView::Symbol(_)) {
            return Err(crate::invalid(
                "unknowns",
                "solve solves for symbols, such as Symbol(\"x\")",
            ));
        }
        if result.contains(unknown) {
            return Err(crate::invalid("unknowns", "an unknown is listed twice"));
        }
        result.push(*unknown);
    }
    if result.is_empty() {
        let mut symbols = Vec::new();
        for &form in forms {
            for symbol in verin_rewriting::free_symbols(ctx, form)? {
                if !symbols.contains(&symbol) {
                    symbols.push(symbol);
                }
            }
        }
        match symbols.as_slice() {
            [only] => result.push(*only),
            [] => {
                return Err(crate::invalid(
                    "unknowns",
                    "the equations have no symbol to solve for",
                ));
            }
            _ => {
                return Err(crate::invalid(
                    "unknowns",
                    "name the unknowns: the equations have several symbols",
                ));
            }
        }
    }
    Ok(result)
}

pub(crate) struct Solver<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) method: Method,
    /// Where the equations are defined, as conditions on the parameters
    /// alone (`y ≠ 0` for `(x + 1)/y = 0`): attached to the solution as
    /// guards, not cases.
    pub(crate) definedness: RefCell<Vec<Expr>>,
}

/// How deep parameter cases of parameter cases go before the rest stays
/// unsolved.
pub(crate) const DEEPEST_CASE: u32 = 3;

impl Solver<'_, '_> {
    /// The cases of `forms = 0` solved for `unknowns`.
    pub(crate) fn solve(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        let ctx = self.ctx;
        self.ctx.check()?;
        // Equations without unknowns are conditions on the parameters.
        let mut rest = Vec::new();
        let mut conditions = Vec::new();
        for &form in forms {
            if build::is_zero(ctx, form)? {
                continue;
            }
            if mentions(ctx, form, unknowns)? {
                rest.push(form);
                continue;
            }
            let zero = build::integer(ctx, 0)?;
            let condition = build::equal(ctx, form, zero)?;
            match build::decide(ctx, condition)? {
                Truth::True => {}
                Truth::False => return value::always(ctx, value::empty_set(ctx)?),
                Truth::Unknown | Truth::UnknownWith(_) => conditions.push(condition),
            }
        }
        if !conditions.is_empty() {
            return self.with_conditions(&conditions, &rest, unknowns, depth);
        }
        if rest.is_empty() {
            return value::always(ctx, self.everything(unknowns)?);
        }
        self.solve_equations(&rest, unknowns, depth)
    }

    /// Where every condition holds, the rest of the equations; elsewhere
    /// nothing.
    fn with_conditions(
        &self,
        conditions: &[Expr],
        rest: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        let ctx = self.ctx;
        let inner = if rest.is_empty() {
            value::always(ctx, self.everything(unknowns)?)?
        } else {
            self.solve_equations(rest, unknowns, depth)?
        };
        let mut cases = Vec::new();
        for case in inner {
            let mut parts = conditions.to_vec();
            parts.push(case.condition);
            if let Some(condition) = build::conjunction(ctx, &parts)? {
                cases.push(Case {
                    condition,
                    set: case.set,
                });
            }
        }
        let all = build::conjunction(ctx, conditions)?
            .ok_or_else(|| crate::internal("undecided conditions were decided"))?;
        let otherwise = ctx.construct_builtin(verin_kernel::BuiltinFunction::Not, &[all])?;
        cases.push(Case {
            condition: otherwise,
            set: value::empty_set(ctx)?,
        });
        Ok(cases)
    }

    /// Every value of the unknowns: each ranges over its domain.
    pub(crate) fn everything(&self, unknowns: &[Expr]) -> Result<Expr, Error> {
        let element = value::element(self.ctx, unknowns)?;
        value::image_set(self.ctx, element, unknowns)
    }

    /// The unevaluated solution set, for every parameter value.
    pub(crate) fn unsolved(&self, forms: &[Expr], unknowns: &[Expr]) -> Result<Vec<Case>, Error> {
        value::always(self.ctx, self.unsolved_set(forms, unknowns)?)
    }

    pub(crate) fn unsolved_set(&self, forms: &[Expr], unknowns: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let zero = build::integer(ctx, 0)?;
        let mut equations = Vec::with_capacity(forms.len());
        for &form in forms {
            equations.push(build::equal(ctx, form, zero)?);
        }
        crate::function::unsolved(ctx, &equations, unknowns)
    }

    fn solve_equations(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        let ctx = self.ctx;
        let mut polynomials = Vec::with_capacity(forms.len());
        let forms = &self.without_parameter_denominators(forms, unknowns)?;
        for &form in forms {
            match polynomial::read(ctx, form, unknowns)? {
                Some(p) => polynomials.push(p),
                None => return self.solve_other(forms, unknowns, depth),
            }
        }
        self.solve_polynomials(forms, &polynomials, unknowns, depth)
    }

    /// `forms` with denominators free of the unknowns cleared: `d ≠ 0` is
    /// where the equation is defined (recorded beside the answer), and
    /// there `n/d = 0` is `n = 0`.
    fn without_parameter_denominators(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
    ) -> Result<Vec<Expr>, Error> {
        let ctx = self.ctx;
        let mut result = Vec::with_capacity(forms.len());
        for &form in forms {
            if !has_negative_power(ctx, form, &mut Vec::new())? {
                result.push(form);
                continue;
            }
            let (numerator, denominator) = polynomial::fraction(ctx, form)?;
            if mentions(ctx, denominator, unknowns)?
                || build::rational_value(ctx, denominator)?.is_some()
            {
                result.push(form);
                continue;
            }
            let zero = build::integer(ctx, 0)?;
            let condition = build::not_equal(ctx, denominator, zero)?;
            let mut definedness = self.definedness.borrow_mut();
            if !definedness.contains(&condition) {
                definedness.push(condition);
            }
            result.push(numerator);
        }
        Ok(result)
    }

    /// Polynomial equations in the unknowns.
    pub(crate) fn solve_polynomials(
        &self,
        forms: &[Expr],
        polynomials: &[Polynomial],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        let ctx = self.ctx;
        let linear = polynomials.iter().all(|p| p.total_degree() <= 1);
        let parameters = parameters(ctx, forms, unknowns)?;
        if linear && self.method.allows(Method::Gauss) {
            return linear::solve(self, forms, polynomials, unknowns, depth);
        }
        if let Some(cases) = crate::blocks::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if unknowns.len() == 1 && self.method.allows(Method::Polynomial) {
            return univariate::solve(self, forms, polynomials, unknowns[0], depth);
        }
        if self.method == Method::Automatic
            && let Some(cases) =
                crate::elimination::solve(self, forms, polynomials, unknowns, depth)?
        {
            return Ok(cases);
        }
        if parameters.is_empty()
            && self.method.allows(Method::Groebner)
            && domain::all_standard(ctx, unknowns)?
        {
            return groebner::solve(self, forms, polynomials, unknowns);
        }
        self.unsolved(forms, unknowns)
    }

    /// Equations that are not all polynomial: rational functions, and one
    /// equation in one unknown through inverse functions.
    fn solve_other(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        if let Some(cases) = crate::blocks::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if let Some(cases) = rational::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && let Some(cases) = crate::products::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.method.allows(Method::Inverse)
            && let Some(cases) = inverse::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        self.unsolved(forms, unknowns)
    }
}

/// Whether `e` has a power with a negative exponent (a denominator).
fn has_negative_power(ctx: &Ctx<'_>, e: Expr, seen: &mut Vec<Expr>) -> Result<bool, Error> {
    if seen.contains(&e) {
        return Ok(false);
    }
    seen.push(e);
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            if function == verin_kernel::BuiltinFunction::Power.id()
                && let NodeView::Integer(n) = ctx.view(arguments[1])?
                && n.is_negative()
            {
                return Ok(true);
            }
            if function == verin_kernel::BuiltinFunction::Power.id()
                && let NodeView::Rational(r) = ctx.view(arguments[1])?
                && r.signum() < 0
            {
                return Ok(true);
            }
            for &argument in arguments {
                if has_negative_power(ctx, argument, seen)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        NodeView::Guarded { value, .. } => has_negative_power(ctx, value, seen),
        _ => Ok(false),
    }
}

/// The symbols of `forms` that are not unknowns.
pub(crate) fn parameters(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    unknowns: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let mut result = Vec::new();
    for &form in forms {
        for symbol in build::symbols(ctx, form)? {
            if !unknowns.contains(&symbol) && !result.contains(&symbol) {
                result.push(symbol);
            }
        }
    }
    Ok(result)
}
