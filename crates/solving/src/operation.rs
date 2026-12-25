//! The `solve` operation: reading the input, choosing a method, and the
//! unsolved case where no method applies.

use std::cell::{Cell, RefCell};

use verin_kernel::{Ctx, Error, Expr, NodeView, Truth, Value};

use crate::build::{self, mentions};
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};
use crate::{domain, equations, groebner, inverse, linear, rational, univariate};

/// Algorithm selection, never a change in the equations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Method {
    Gauss,
    Groebner,
    Polynomial,
    Inverse,
    Lu,
    Resultant,
    Separable,
}

const METHODS: &[(&str, Method)] = &[
    ("gauss", Method::Gauss),
    ("groebner", Method::Groebner),
    ("polynomial", Method::Polynomial),
    ("inverse", Method::Inverse),
    ("lu", Method::Lu),
    ("resultant", Method::Resultant),
    ("separable", Method::Separable),
];
const ALL: u16 = (1 << METHODS.len()) - 1;

impl Method {
    const fn bit(self) -> u16 {
        1 << self as u16
    }
}

#[derive(Clone, Copy)]
struct Selection {
    allowed: u16,
    /// A pinned method has no automatic-only composite algorithms.
    automatic: bool,
}

fn method_bit(text: &str, parameter: &str) -> Result<u16, Error> {
    if text == "auto" {
        return Ok(ALL);
    }
    if let Some((_, method)) = METHODS.iter().find(|(name, _)| *name == text) {
        return Ok(method.bit());
    }
    let names = METHODS.iter().map(|&(name, _)| name).chain(["auto"]);
    let nearest = names
        .clone()
        .map(|name| (name_distance(text, name), name))
        .min()
        .filter(|(edits, _)| *edits <= 2)
        .map(|(_, name)| format!(" (did you mean {name:?}?)"))
        .unwrap_or_default();
    Err(crate::invalid(
        parameter,
        format!(
            "solve has no method {text:?}{nearest}; the methods are {}",
            names.collect::<Vec<_>>().join(", ")
        ),
    ))
}

/// Edit distance to the short ASCII names we accept. The row is bounded
/// by the longest built-in name, even for an arbitrary input string.
fn name_distance(input: &str, candidate: &str) -> usize {
    let mut row: Vec<_> = (0..=candidate.len()).collect();
    for (i, a) in input.chars().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, b) in candidate.chars().enumerate() {
            let substitution = diagonal + usize::from(a != b);
            diagonal = row[j + 1];
            row[j + 1] = substitution.min(row[j] + 1).min(diagonal + 1);
        }
    }
    row[candidate.len()]
}

fn mask(value: &Value, parameter: &str, default: u16) -> Result<u16, Error> {
    match value {
        Value::Nothing => Ok(default),
        // Older replay payloads contain a single text value.
        Value::Text(name) => method_bit(name, parameter),
        Value::List(names) => names.iter().try_fold(0, |mask, value| {
            let Value::Text(name) = value else {
                return Err(crate::invalid(parameter, "choose methods by name"));
            };
            Ok(mask | method_bit(name, parameter)?)
        }),
        _ => Err(crate::invalid(parameter, "choose methods by name")),
    }
}

fn selection(method: &Value, exclude: &Value) -> Result<Selection, Error> {
    let selected = mask(method, "method", ALL)?;
    if selected == 0 {
        return Err(crate::invalid("method", "choose at least one solve method"));
    }
    let allowed = selected & !mask(exclude, "method_exclude", 0)?;
    if allowed == 0 {
        return Err(crate::invalid("method_exclude", "no methods left"));
    }
    Ok(Selection {
        allowed,
        automatic: !selected.is_power_of_two(),
    })
}

pub(crate) fn solve_operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [
        Value::Expr(expression),
        Value::List(vars),
        method,
        options @ ..,
    ] = args
    else {
        return Err(crate::invalid(
            "expression",
            "solve takes equations, unknowns and a method",
        ));
    };
    // Legacy recorded calls have only the three original arguments.
    let defaults = [const { Value::Nothing }; 6];
    let [domain, given, over, modulus, for_all, exclude] = (if options.is_empty() {
        &defaults[..]
    } else {
        options
    }) else {
        return Err(crate::invalid("expression", "invalid solve options"));
    };
    let selection = selection(method, exclude)?;
    if let [Value::Expr(unknown)] = vars.as_slice()
        && matches!(ctx.view(*unknown)?, NodeView::Symbol(_))
        && ctx
            .facts(*unknown)?
            .domain
            .shape
            .as_ref()
            .is_some_and(|shape| shape.0.len() == 1)
    {
        for (name, option) in [
            ("domain", domain),
            ("given", given),
            ("over", over),
            ("modulus", modulus),
            ("for_all", for_all),
        ] {
            if !matches!(option, Value::Nothing) {
                return Err(crate::invalid(
                    name,
                    "this option is not supported for a vector unknown",
                ));
            }
        }
        let solver = Solver {
            ctx,
            selection,
            ordinary: true,
            definedness: RefCell::new(Vec::new()),
            next_integer_parameter: Cell::new(2),
        };
        return crate::vector::solve(&solver, *expression, *unknown).map(Value::Expr);
    }
    let mut input = equations::read(ctx, *expression)?;
    let unknowns = unknown_arguments(ctx, vars, &input.equations, for_all)?;
    let ordinary = matches!((modulus, for_all), (Value::Nothing, Value::Nothing));
    let solver = Solver {
        ctx,
        selection,
        ordinary,
        definedness: RefCell::new(Vec::new()),
        next_integer_parameter: Cell::new(2 + unknowns.len() as u32),
    };
    let restricted = crate::request::prepare(
        ctx, &mut input, &unknowns, domain, given, over, modulus, for_all,
    )?;
    let mut unsupported = restricted || solver.only(Method::Separable);
    for &form in &input.forms {
        unsupported = unsupported || ctx.may_be_infinite(form)?;
    }
    let cases = if let Value::Integer(m) = modulus
        && selection.automatic
        && solver.allows(Method::Gauss)
        && let Some(cases) = crate::diophantine::solve_congruences(ctx, &input.forms, &unknowns, m)?
    {
        cases
    } else if restricted
        && solver.allows(Method::Separable)
        && matches!(for_all, Value::Nothing)
        && matches!(modulus, Value::Nothing)
        && let Some(cases) = crate::separable::solve(ctx, &input, &unknowns, given, over)?
    {
        cases
    } else if unsupported {
        value::always(
            ctx,
            crate::function::unsolved(ctx, &input.equations, &unknowns)?,
        )?
    } else {
        let ordinary_result = (|| {
            // Squaring preserves equality over the reals, not congruence.
            // Universal preparation also changes the original form indices.
            let cases = if input.local.is_empty() {
                if ordinary {
                    equations::lower_magnitudes(ctx, &mut input.forms, &input.magnitudes, &[])?;
                }
                solver.solve_qualified(&input.forms, &input.constraints, &unknowns, &[])?
            } else {
                let local = unknowns
                    .iter()
                    .map(|x| {
                        input
                            .local
                            .iter()
                            .find(|(v, _)| v == x)
                            .map_or(*x, |(_, u)| *u)
                    })
                    .collect::<Vec<_>>();
                let mut forms = input
                    .forms
                    .iter()
                    .map(|&f| verin_rewriting::substitute_exact(ctx, f, &input.local))
                    .collect::<Result<Vec<_>, _>>()?;
                if ordinary {
                    equations::lower_magnitudes(ctx, &mut forms, &input.magnitudes, &input.local)?;
                }
                solver.solve_qualified(&forms, &input.constraints, &local, &input.local)?
            };
            let mut next = solver.next_integer_parameter.get();
            let result = crate::request::filter(ctx, &input, &unknowns, cases, &mut next);
            solver.next_integer_parameter.set(next);
            result
        })();
        match ordinary_result {
            Ok(cases) => cases,
            Err(error)
                if ordinary
                    && selection.automatic
                    && matches!(error.kind, verin_kernel::ErrorKind::NotPolynomial) =>
            {
                solver.definedness.take();
                let by_arms = if input.local.is_empty() {
                    crate::piecewise::solve(&solver, &input, &unknowns)?
                } else {
                    None
                };
                match by_arms {
                    Some(cases) => cases,
                    // A part polynomial algebra can't read (`Γ(x)`, with its
                    // poles) is a region no method handles.
                    None => value::always(
                        ctx,
                        crate::function::unsolved(ctx, &input.equations, &unknowns)?,
                    )?,
                }
            }
            Err(error) => return Err(error),
        }
    };
    let mut result = value::solution(ctx, &input.equations, &unknowns, &cases)?;
    let mut guards = input.guards;
    for condition in solver.definedness.take() {
        if !guards.contains(&condition) {
            guards.push(condition)
        }
    }
    if !guards.is_empty() {
        result = ctx.guarded(result, &guards)?;
    }
    // The existing certificate states the unqualified algebraic problem.
    if ctx.recording()
        && !restricted
        && input.constraints.is_empty()
        && [domain, given, over, modulus, for_all]
            .iter()
            .all(|v| matches!(v, Value::Nothing))
    {
        crate::certificates::record(ctx, args, result)?;
    }
    Ok(Value::Expr(result))
}

fn unknown_arguments(
    ctx: &Ctx<'_>,
    unknowns: &[Value],
    forms: &[Expr],
    for_all: &Value,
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
                if !matches!(for_all, Value::Expr(x) if *x==symbol) && !symbols.contains(&symbol) {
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
    selection: Selection,
    ordinary: bool,
    /// Distinct in independent blocks. Start after the inverse and local
    /// domain slots; the restriction pass starts after the integer slots.
    pub(crate) next_integer_parameter: Cell<u32>,
    /// Where the equations are defined, as conditions on the parameters
    /// alone (`y ≠ 0` for `(x + 1)/y = 0`): attached to the solution as
    /// guards, not cases.
    pub(crate) definedness: RefCell<Vec<Expr>>,
}

/// How deep parameter cases of parameter cases go before the rest stays
/// unsolved.
pub(crate) const DEEPEST_CASE: u32 = 3;

/// A negative rational power of a finite complex scalar is nonzero
/// wherever it is defined. Remove parameter reciprocals from a product
/// with a reciprocal radical, but keep their original domain tests.
fn clear_parameter_radicals(
    ctx: &Ctx<'_>,
    form: Expr,
    unknowns: &[Expr],
) -> Result<Option<(Expr, Vec<Expr>)>, Error> {
    use verin_kernel::BuiltinFunction as F;
    let Some(parts) = build::builtin_arguments(ctx, form, F::Multiply)? else {
        return Ok(None);
    };
    let mut fractional = false;
    let mut numerator = Vec::new();
    let mut removed = Vec::new();
    for &part in parts {
        if let Some(&[base, exponent]) = build::builtin_arguments(ctx, part, F::Power)?
            && let Some(q) = build::rational_value(ctx, exponent)?
            && q.signum() < 0
            && ctx.facts(base)?.is_finite_scalar()
            && !mentions(ctx, base, unknowns)?
        {
            fractional |= matches!(ctx.view(exponent)?, NodeView::Rational(_));
            removed.push(part);
        } else {
            numerator.push(part);
        }
    }
    if !fractional || numerator.is_empty() {
        return Ok(None);
    }
    let value = build::multiply(ctx, &numerator)?;
    if !ctx.facts(value)?.is_finite_scalar() {
        return Ok(None);
    }
    let guards = verin_core_functions::generator_guards(ctx, &removed, &[])?;
    for &guard in &guards {
        if !build::is_builtin(ctx, guard, F::NotEqual)? || mentions(ctx, guard, unknowns)? {
            return Ok(None);
        }
    }
    Ok(Some((value, guards)))
}

impl Solver<'_, '_> {
    pub(crate) fn for_arm(&self) -> Self {
        Self {
            ctx: self.ctx,
            selection: self.selection,
            ordinary: self.ordinary,
            definedness: RefCell::new(Vec::new()),
            next_integer_parameter: Cell::new(self.next_integer_parameter.get()),
        }
    }

    pub(crate) fn allows(&self, m: Method) -> bool {
        self.selection.allowed & m.bit() != 0
    }

    fn only(&self, m: Method) -> bool {
        self.selection.allowed == m.bit()
    }
    fn solve_qualified(
        &self,
        forms: &[Expr],
        constraints: &[Expr],
        unknowns: &[Expr],
        local: &[(Expr, Expr)],
    ) -> Result<Vec<Case>, Error> {
        use crate::diophantine::{self, bounded};
        let ctx = self.ctx;
        if !constraints.is_empty()
            && self.ordinary
            && self.selection.automatic
            && self.allows(Method::Polynomial)
            && (2..=bounded::MAX_UNKNOWNS).contains(&unknowns.len())
            && bounded::has_order(ctx, constraints)?
            && diophantine::all_integer(ctx, unknowns)?
            && let Some(cases) = bounded::solve_qualified(ctx, forms, constraints, unknowns, local)?
        {
            return Ok(cases);
        }
        self.solve(forms, unknowns, 0)
    }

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
            // A closed residual is either an identity or a contradiction;
            // it cannot become an exceptional value of a parameter.
            use verin_algebra::zero::{Zero, classify};
            match classify(ctx, form)? {
                Zero::Yes => continue,
                Zero::No => return value::always(ctx, value::empty_set(ctx)?),
                Zero::Symbolic => {}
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
        let mut forms = self.without_parameter_denominators(forms, unknowns)?;
        if self.selection.automatic {
            for form in &mut forms {
                *form = scalar_power_base(ctx, *form)?;
            }
        }
        let forms = &forms;
        for &form in forms {
            match polynomial::read(ctx, form, unknowns)? {
                Some(p) => polynomials.push(p),
                None => return self.solve_other(forms, unknowns, depth),
            }
        }
        self.solve_polynomials(forms, &polynomials, unknowns, depth)
    }

    /// Equations that are not all polynomial. The methods there solve over
    /// the reals or the complex numbers; an unknown declared in another set
    /// keeps the solutions in it.
    fn solve_other(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        let cases = self.solve_by_method(forms, unknowns, depth)?;
        if domain::all_standard(self.ctx, unknowns)? {
            return Ok(cases);
        }
        domain::restrict(self, cases, forms, unknowns)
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
            if !has_negative_power(ctx, form, &mut verin_kernel::IdSet::default())? {
                result.push(form);
                continue;
            }
            if let Some((numerator, guards)) = clear_parameter_radicals(ctx, form, unknowns)? {
                let mut definedness = self.definedness.borrow_mut();
                for guard in guards {
                    if !definedness.contains(&guard) {
                        definedness.push(guard);
                    }
                }
                result.push(numerator);
                continue;
            }
            let polynomial::Fraction {
                numerator,
                denominator,
                guards,
            } = polynomial::fraction(ctx, form)?;
            if !guards.is_empty()
                || mentions(ctx, denominator, unknowns)?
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
        if linear && (self.allows(Method::Gauss) || self.allows(Method::Lu)) {
            if self.selection.automatic
                && self.allows(Method::Gauss)
                && crate::diophantine::all_integer(ctx, unknowns)?
                && let Some(cases) = crate::diophantine::solve(self, forms, polynomials, unknowns)?
            {
                return Ok(cases);
            }
            return linear::solve(self, forms, polynomials, unknowns, depth);
        }
        if self.selection.automatic
            && self.allows(Method::Polynomial)
            && let ([form], [p], [x, y]) = (forms, polynomials, unknowns)
            && crate::diophantine::all_integer(ctx, unknowns)?
            && let Some(cases) = crate::diophantine::solve_quadratic(self, *form, p, [*x, *y])?
        {
            return Ok(cases);
        }
        if depth == 0
            && self.ordinary
            && self.selection.automatic
            && self.allows(Method::Polynomial)
            && (2..=crate::diophantine::bounded::MAX_UNKNOWNS).contains(&unknowns.len())
            && crate::diophantine::all_integer(ctx, unknowns)?
            && let Some(cases) =
                crate::diophantine::bounded::solve_equations(ctx, forms, polynomials, unknowns)?
        {
            return Ok(cases);
        }
        if self.only(Method::Resultant)
            || (unknowns.len() == 2
                && self.allows(Method::Resultant)
                && !self.allows(Method::Groebner))
        {
            if unknowns.len() == 2
                && domain::all_standard(ctx, unknowns)?
                && parameters(ctx, forms, unknowns)?.is_empty()
                && polynomials
                    .iter()
                    .map(|p| p.is_rational(ctx))
                    .collect::<Result<Vec<_>, _>>()?
                    .into_iter()
                    .all(|b| b)
            {
                return crate::resultant::solve(self, forms, unknowns, depth);
            }
            if self.only(Method::Resultant) {
                return self.unsolved(forms, unknowns);
            }
        }
        if let Some(cases) = crate::blocks::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if unknowns.len() == 1 && self.allows(Method::Polynomial) {
            return univariate::solve(self, forms, polynomials, unknowns[0], depth);
        }
        if self.selection.automatic && self.allows(Method::Polynomial) {
            if let Some(cases) =
                crate::elimination::solve(self, forms, polynomials, unknowns, depth)?
            {
                return Ok(cases);
            }
            if let ([p], &[x, y]) = (polynomials, unknowns)
                && let Some(cases) = crate::curve::solve(self, p, [x, y])?
            {
                return Ok(cases);
            }
        }
        if self.allows(Method::Groebner)
            && domain::all_standard(ctx, unknowns)?
            && parameters(ctx, forms, unknowns)?.is_empty()
        {
            return groebner::solve(self, forms, polynomials, unknowns);
        }
        self.unsolved(forms, unknowns)
    }

    /// Rational functions, and one equation in one unknown through inverse
    /// functions.
    fn solve_by_method(
        &self,
        forms: &[Expr],
        unknowns: &[Expr],
        depth: u32,
    ) -> Result<Vec<Case>, Error> {
        if let Some(cases) = crate::blocks::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if self.selection.automatic
            && let Some(cases) = crate::blocks::assignments(self.ctx, forms, unknowns)?
        {
            return Ok(cases);
        }
        if let Some(cases) = rational::solve(self, forms, unknowns, depth)? {
            return Ok(cases);
        }
        if let [unknown] = unknowns
            && self.selection.automatic
            && self.allows(Method::Polynomial)
            && let Some(cases) = crate::radical::solve(self, forms, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::lambert::squared_power(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::logarithms::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::exponential::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::lambert::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::lambert::affine_sum(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::lambert::reciprocal_sum(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        // Clear a shared inverse-kernel denominator before factoring,
        // which cannot by itself establish the domain of periodic families.
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && has_negative_power(self.ctx, *form, &mut verin_kernel::IdSet::default())?
            && let Some(cases) = inverse::solve_laurent(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && let Some(cases) = crate::products::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = crate::same_trig::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        if let ([form], [unknown]) = (forms, unknowns)
            && self.allows(Method::Inverse)
            && let Some(cases) = inverse::solve(self, *form, *unknown, depth)?
        {
            return Ok(cases);
        }
        self.unsolved(forms, unknowns)
    }
}

/// Positive integer powers preserve a scalar's zero set. Remove the
/// power before expanding a repeated root into opaque coefficients, but
/// leave fractional and negative powers (and potentially shaped values)
/// alone. The base keeps its own domain and any guards it carries.
fn scalar_power_base(ctx: &Ctx<'_>, mut form: Expr) -> Result<Expr, Error> {
    use verin_kernel::BuiltinFunction as F;
    while let Some(&[base, exponent]) = build::builtin_arguments(ctx, form, F::Power)?
        && let NodeView::Integer(power) = ctx.view(exponent)?
        && !power.is_zero()
        && !power.is_negative()
        && ctx.facts(base)?.is_finite_scalar()
    {
        ctx.check()?;
        form = base;
    }
    Ok(form)
}

/// Whether `e` has a power with a negative exponent (a denominator).
fn has_negative_power(
    ctx: &Ctx<'_>,
    e: Expr,
    seen: &mut verin_kernel::IdSet<Expr>,
) -> Result<bool, Error> {
    if !seen.insert(e) {
        return Ok(false);
    }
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
