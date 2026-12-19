//! Complete case splits over the parameters. The generic antiderivative
//! holds wherever no inverted coefficient vanishes; each such polynomial
//! `c` is factored, and where a factor is linear in a parameter symbol
//! the special case `c = 0` is integrated again with that parameter
//! substituted (`∫ 1/(a x² + 1)` at `a = 0` is `x`). Factors that cannot
//! be solved this way keep the generic branch under `c ≠ 0`, and the
//! otherwise branch is the unevaluated integral: the value is total and
//! nothing in it is false.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational, Truth,
};
use verin_polynomials::MultivariateIntegerPolynomial as Polynomial;
use verin_rewriting::decide_condition;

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
    for factor in &factors {
        let expression = crate::build::parameter_polynomial(builder, factor)?;
        let solved = if depth < DEEPEST_CASE {
            solve_linear(builder, factor)?
        } else {
            None
        };
        match solved {
            Some((parameter, value)) => {
                // Where the substitution is undefined, so is the integrand
                // for every `x`: no branch is needed (the generic value is
                // undefined there too).
                let special =
                    match verin_rewriting::substitute(ctx, integrand, &[(parameter, value)]) {
                        Ok(special) => special,
                        Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                            continue;
                        }
                        Err(error) => return Err(error),
                    };
                let value = integrator.integrate(special, depth + 1)?;
                arguments.push(value);
                arguments.push(ctx.construct_builtin(BuiltinFunction::Equal, &[expression, zero])?);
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

/// Build only reachable branches when the condition is already decided.
pub(crate) fn choose(
    ctx: &Ctx<'_>,
    condition: Expr,
    yes: impl FnOnce() -> Result<Expr, Error>,
    no: impl FnOnce() -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    match decide_condition(ctx, condition)? {
        Truth::True => yes(),
        Truth::False => no(),
        Truth::Unknown | Truth::UnknownWith(_) => ctx.construct_builtin(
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
