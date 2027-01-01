//! Complete case splits over the parameters. The generic antiderivative
//! holds wherever no inverted coefficient vanishes; each such polynomial
//! `c` is factored, and where a factor is linear in a parameter symbol
//! the special case `c = 0` is integrated again with that parameter
//! substituted (`∫ 1/(a x² + 1)` at `a = 0` is `x`). Factors that cannot
//! be solved this way keep the generic branch under `c ≠ 0`, and the
//! otherwise branch is the unevaluated integral: the value is total and
//! nothing in it is false.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational};
use verin_polynomials::MultivariateIntegerPolynomial as Polynomial;
use verin_rewriting::{Decision, decide_condition};

use crate::build::Builder;
use crate::operation::{DEEPEST_CASE, Integrator};
use crate::polynomial_error;

pub(crate) fn split(
    integrator: &Integrator<'_, '_>,
    builder: &Builder<'_, '_>,
    integrand: Expr,
    generic: Expr,
    conditions: &[Polynomial],
    depth: u32,
) -> Result<Expr, Error> {
    split_with(
        integrator,
        builder,
        integrand,
        generic,
        conditions,
        depth,
        &|special, depth| integrator.integrate(special, depth),
    )
}

/// [`split`], with each special integrand integrated by `again` (given the
/// case depth), which may integrate it differently from the integrator.
pub(crate) fn split_with(
    integrator: &Integrator<'_, '_>,
    builder: &Builder<'_, '_>,
    integrand: Expr,
    generic: Expr,
    conditions: &[Polynomial],
    depth: u32,
    again: &dyn Fn(Expr, u32) -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    if conditions.is_empty() {
        return Ok(generic);
    }
    let ctx = integrator.ctx;
    let mut factors: Vec<Polynomial> = Vec::new();
    for condition in conditions {
        for factor in irreducible_factors(condition, ctx)? {
            if factor.total_degree().unwrap_or(0) > 0 && !factors.contains(&factor) {
                factors.push(factor);
            }
        }
    }
    let zero = builder.integer(0)?;
    let mut arguments = Vec::new();
    let mut unsolved = Vec::new();
    // `∫ f` with `parameter = value`; `None` where that substitution, or the
    // integrand it gives, is undefined for every `x`: no branch is needed
    // there (the generic value is undefined there too).
    let special = |parameter: Expr, value: Expr| -> Result<Option<Expr>, Error> {
        let special = match verin_rewriting::substitute(ctx, integrand, &[(parameter, value)]) {
            Ok(special) => special,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
            Err(error) => return Err(error),
        };
        // Construction may guard the special integrand (`0` where a
        // cancelled denominator is nonzero): integrate its value and keep
        // the guards on the primitive.
        let (bare, guards) = match ctx.view(special)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (special, Vec::new()),
        };
        match again(bare, depth + 1) {
            Ok(value) => ctx.guarded(value, &guards).map(Some),
            Err(error)
                if matches!(error.kind, ErrorKind::Undefined { .. })
                    && reads_undefined(integrator, bare)? =>
            {
                Ok(None)
            }
            Err(error) => Err(error),
        }
    };
    for factor in &factors {
        let expression = crate::build::parameter_polynomial(builder, factor)?;
        let solved = if depth < DEEPEST_CASE {
            match solve_linear(builder, factor)? {
                Some(solution) => Some((None, solution)),
                None => solve_through_coefficient(builder, factor)?
                    .map(|(coefficient, solution)| (Some(coefficient), solution)),
            }
        } else {
            None
        };
        match solved {
            Some((coefficient, (parameter, value))) => {
                // A coefficient `k` of the solved parameter that may vanish
                // comes first: where `k = 0` the integrand is integrated
                // again with `k` solved instead, so `parameter = value`
                // never divides by zero.
                if let Some((k, (k_parameter, k_value))) = coefficient
                    && let Some(value) = special(k_parameter, k_value)?
                {
                    arguments.push(value);
                    arguments.push(ctx.construct_builtin(BuiltinFunction::Equal, &[k, zero])?);
                }
                if let Some(value) = special(parameter, value)? {
                    arguments.push(value);
                    arguments
                        .push(ctx.construct_builtin(BuiltinFunction::Equal, &[expression, zero])?);
                }
            }
            None => unsolved
                .push(ctx.construct_builtin(BuiltinFunction::NotEqual, &[expression, zero])?),
        }
    }
    let otherwise = ctx.construct_builtin(BuiltinFunction::True, &[])?;
    arguments.push(generic);
    if unsolved.is_empty() {
        arguments.push(otherwise);
    } else {
        let condition = if unsolved.len() == 1 {
            unsolved[0]
        } else {
            ctx.construct_builtin(BuiltinFunction::And, &unsolved)?
        };
        arguments.push(condition);
        arguments.push(integrator.unevaluated(integrand)?);
        arguments.push(otherwise);
    }
    ctx.construct_builtin(BuiltinFunction::Piecewise, &arguments)
}

/// Whether `e` is a rational function whose reading divides by an
/// identically zero denominator: then it is undefined for every `x`, like
/// an integrand whose substitution is undefined.
fn reads_undefined(integrator: &Integrator<'_, '_>, e: Expr) -> Result<bool, Error> {
    let ctx = integrator.ctx;
    let mut dependence = crate::dependence::Dependence::new(integrator.variable);
    let Some(parameters) = crate::reading::parameters(ctx, &mut dependence, e)? else {
        return Ok(false);
    };
    let field = crate::field::ParameterField::new(ctx, parameters.len());
    match crate::reading::read(&field, &dependence, &parameters, e) {
        Ok(_) => Ok(false),
        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => Ok(true),
        Err(error) => Err(error),
    }
}

/// The distinct irreducible factors of `c`; a monomial's are its
/// variables and a linear polynomial is its own, without factoring.
fn irreducible_factors(
    c: &Polynomial,
    ctx: &verin_kernel::Ctx<'_>,
) -> Result<Vec<Polynomial>, Error> {
    let count = c.variable_count();
    if let [(monomial, _)] = c.terms() {
        let mut variables = Vec::new();
        for (index, &exponent) in monomial.exponents().iter().enumerate() {
            if exponent > 0
                && let Some(variable) = Polynomial::variable(count, c.order(), index)
            {
                variables.push(variable);
            }
        }
        return Ok(variables);
    }
    if c.total_degree() == Some(1) {
        let content = c.content(ctx.run())?;
        let terms = c
            .terms()
            .iter()
            .map(|(monomial, value)| -> Result<_, Error> {
                Ok((monomial.clone(), value.divide_floor(&content, ctx.run())?.0))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        let primitive = Polynomial::new(count, c.order(), terms).map_err(polynomial_error)?;
        let primitive = if primitive
            .leading_term()
            .is_some_and(|(_, v)| v.is_negative())
        {
            primitive.negate()
        } else {
            primitive
        };
        return Ok(vec![primitive]);
    }
    let factorization = c.factor(ctx.run()).map_err(polynomial_error)?;
    Ok(factorization
        .factors
        .into_iter()
        .map(|(factor, _)| factor)
        .collect())
}

/// `c = 0` solved for a parameter symbol in which `c` is linear with an
/// integer coefficient: `(parameter, value)`.
fn solve_linear(builder: &Builder<'_, '_>, c: &Polynomial) -> Result<Option<(Expr, Expr)>, Error> {
    let ctx = builder.ctx;
    for (index, &parameter) in builder.parameters.iter().enumerate() {
        if !matches!(ctx.view(parameter)?, NodeView::Symbol(_)) {
            continue;
        }
        let mut coefficient: Option<Integer> = None;
        let mut linear = true;
        let mut rest = Vec::new();
        for (monomial, value) in c.terms() {
            let exponent = monomial.exponents()[index];
            match exponent {
                0 => rest.push((monomial.clone(), value.clone())),
                1 if monomial.total_degree() == 1 => coefficient = Some(value.clone()),
                _ => linear = false,
            }
        }
        let (true, Some(coefficient)) = (linear, coefficient) else {
            continue;
        };
        let rest =
            Polynomial::new(c.variable_count(), c.order(), rest).map_err(polynomial_error)?;
        let rest = crate::build::parameter_polynomial(builder, &rest)?;
        let scale = Rational::new(Integer::from_i64(-1), coefficient, ctx.run())?;
        let value = builder.multiply(&[builder.rational(&scale)?, rest])?;
        return Ok(Some((parameter, value)));
    }
    Ok(None)
}

/// `c = 0` solved for a parameter symbol `p` in which `c = k p + r` is
/// linear with a coefficient `k` that is not a number but is itself solved
/// by [`solve_linear`]: `(k, (k's parameter, its value), (p, -r/k))`.
#[allow(clippy::type_complexity)]
fn solve_through_coefficient(
    builder: &Builder<'_, '_>,
    c: &Polynomial,
) -> Result<Option<((Expr, (Expr, Expr)), (Expr, Expr))>, Error> {
    let ctx = builder.ctx;
    for (index, &parameter) in builder.parameters.iter().enumerate() {
        if !matches!(ctx.view(parameter)?, NodeView::Symbol(_)) {
            continue;
        }
        let mut coefficient = Vec::new();
        let mut rest = Vec::new();
        let mut linear = true;
        for (monomial, value) in c.terms() {
            match monomial.exponents()[index] {
                0 => rest.push((monomial.clone(), value.clone())),
                1 => coefficient.push((monomial.with_exponent(index, 0), value.clone())),
                _ => linear = false,
            }
        }
        if !linear || coefficient.is_empty() {
            continue;
        }
        let k = Polynomial::new(c.variable_count(), c.order(), coefficient)
            .map_err(polynomial_error)?;
        if k.total_degree().unwrap_or(0) == 0 {
            continue;
        }
        let Some(k_solution) = solve_linear(builder, &k)? else {
            continue;
        };
        let rest =
            Polynomial::new(c.variable_count(), c.order(), rest).map_err(polynomial_error)?;
        let k = crate::build::parameter_polynomial(builder, &k)?;
        let rest = crate::build::parameter_polynomial(builder, &rest)?;
        let value = builder.divide(builder.multiply(&[builder.integer(-1)?, rest])?, k)?;
        return Ok(Some(((k, k_solution), (parameter, value))));
    }
    Ok(None)
}

/// Build only reachable branches when the condition is already decided.
pub(crate) fn choose(
    ctx: &Ctx<'_>,
    condition: Expr,
    yes: impl FnOnce() -> Result<Expr, Error>,
    no: impl FnOnce() -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    match decide_condition(ctx, condition)? {
        Decision::Everywhere(true) => yes(),
        Decision::Everywhere(false) => no(),
        // Piecewise tests its condition, so it is undefined where the
        // condition is. The single branch has to say so itself.
        Decision::WhereDefined(true) => ctx.guarded(yes()?, &[condition]),
        Decision::WhereDefined(false) => ctx.guarded(
            no()?,
            &[ctx.construct_builtin(BuiltinFunction::Not, &[condition])?],
        ),
        Decision::Unknown => ctx.construct_builtin(
            BuiltinFunction::Piecewise,
            &[
                yes()?,
                condition,
                no()?,
                ctx.construct_builtin(BuiltinFunction::True, &[])?,
            ],
        ),
    }
}
