//! Reading the checker's inputs: polynomials from expressions and lambdas,
//! and balls as rational bounds.

use verin_arithmetic::{Ball, Integer, Rational};
use verin_execution::Run;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};
use verin_polynomials::{IntegerPolynomial, RationalPolynomial};

fn dyadic(mantissa: &Integer, exponent: i64, run: &Run) -> Result<Rational, Error> {
    run.check()?;
    Ok(if exponent >= 0 {
        Rational::from_integer(mantissa.shift_left(exponent as u64))
    } else {
        Rational::new(
            mantissa.clone(),
            Integer::ONE.shift_left(exponent.unsigned_abs()),
            run,
        )?
    })
}

pub(super) fn lower(ball: &Ball, run: &Run) -> Result<Rational, Error> {
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent(), run)?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent(), run)?;
    Ok(middle.subtract(&radius, run)?)
}

pub(super) fn upper(ball: &Ball, run: &Run) -> Result<Rational, Error> {
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent(), run)?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent(), run)?;
    Ok(middle.add(&radius, run)?)
}

/// Propose a dense polynomial with the ring reader; check against the
/// original partial tree before using it, even on the numerical path.
pub(super) fn read_polynomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<IntegerPolynomial>, Error> {
    let Some(p) = read_rational_polynomial(ctx, polynomial, variable)? else {
        return Ok(None);
    };
    use crate::checkers::solutions::witness;
    Ok(witness::proposal(p.content_and_primitive_part(ctx.run()))?.map(|(_, p)| p))
}

pub(crate) fn read_rational_polynomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<RationalPolynomial>, Error> {
    use crate::checkers::{
        closed::solution_trees,
        solutions::{attempt, witness},
    };
    use crate::core::{
        claim::{Subject, proves},
        solutions::horner,
    };
    if let Some(coefficients) =
        verin_algebra::rational_scoped_coefficients(ctx, polynomial, variable)?
    {
        let p = RationalPolynomial::new(coefficients);
        return Ok(matches!(p.degree(), Some(1..)).then_some(p));
    }
    let Some(mut t) = solution_trees(ctx, &[variable], &[polynomial])? else {
        return Ok(None);
    };
    if t.width != 1 {
        return Ok(None);
    }
    let e = t.values.remove(0);
    let Some(q) = witness::polynomial(ctx, 1, &e, &t.literals)? else {
        return Ok(None);
    };
    let Some(p) = witness::proposal(witness::dense(&q))? else {
        return Ok(None);
    };
    if !matches!(p.degree(), Some(1..)) {
        return Ok(None);
    }
    let coeffs = witness::pack(&p, &mut t.literals);
    let Some(h) = attempt(horner(&coeffs, true, &t.literals, ctx.run()))? else {
        return Ok(None);
    };
    if attempt(proves(
        1,
        &Subject::Value(e),
        &Subject::Value(h.tree),
        &t.literals,
        ctx.run(),
    ))? != Some(true)
    {
        return Ok(None);
    }
    Ok(Some(p))
}

/// The polynomial of `#1 ↦ p(#1)`, its body already expanded.
pub(crate) fn read_lambda(ctx: &Ctx<'_>, lambda: Expr) -> Result<Option<IntegerPolynomial>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    read_expanded(ctx, body, ctx.slot(0)?)
}

/// A sum of rational multiples of powers of `variable`, scaled to integer
/// coefficients (no common factor removed).
pub(super) fn read_expanded(
    ctx: &Ctx<'_>,
    expanded: Expr,
    variable: Expr,
) -> Result<Option<IntegerPolynomial>, Error> {
    let terms: Vec<Expr> = match ctx.view(expanded)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => arguments.to_vec(),
        _ => vec![expanded],
    };
    let run = ctx.run();
    let mut coefficients: Vec<Rational> = Vec::new();
    for term in terms {
        let (coefficient, rest) = match ctx.view(term)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() && arguments.len() == 2 => {
                (number(ctx, arguments[0])?, arguments[1])
            }
            _ => match number(ctx, term)? {
                Some(value) => {
                    add_at(&mut coefficients, 0, &value, run)?;
                    continue;
                }
                None => (Some(Rational::ONE), term),
            },
        };
        let Some(coefficient) = coefficient else {
            return Ok(None);
        };
        let power = if rest == variable {
            1
        } else {
            match ctx.view(rest)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Power.id() && arguments[0] == variable => {
                    match ctx.view(arguments[1])? {
                        NodeView::Integer(value) => match value.to_i64() {
                            Some(value) if (1..=100_000).contains(&value) => value as usize,
                            _ => return Ok(None),
                        },
                        _ => return Ok(None),
                    }
                }
                _ => return Ok(None),
            }
        };
        add_at(&mut coefficients, power, &coefficient, run)?;
    }
    let mut denominator = Integer::ONE;
    for value in &coefficients {
        let divisor = denominator.gcd(value.denominator(), run)?;
        denominator = denominator
            .divide_floor(&divisor, run)?
            .0
            .multiply(value.denominator(), run)?;
    }
    let mut integers = Vec::with_capacity(coefficients.len());
    for value in &coefficients {
        let factor = denominator.divide_floor(value.denominator(), run)?.0;
        integers.push(value.numerator().multiply(&factor, run)?);
    }
    let result = IntegerPolynomial::new(integers);
    Ok((result.degree().unwrap_or(0) > 0).then_some(result))
}

fn add_at(
    coefficients: &mut Vec<Rational>,
    power: usize,
    value: &Rational,
    run: &verin_execution::Run,
) -> Result<(), Error> {
    if coefficients.len() <= power {
        coefficients.resize(power + 1, Rational::ZERO);
    }
    coefficients[power] = coefficients[power].add(value, run)?;
    Ok(())
}

pub(crate) fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}
