//! Reading the checker's inputs: polynomials from expressions and lambdas,
//! and balls as rational bounds.

use cedar_arithmetic::{Ball, Integer, Rational};
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Value};
use cedar_polynomials::IntegerPolynomial;

fn dyadic(mantissa: &Integer, exponent: i64) -> Result<Rational, Error> {
    let run = cedar_execution::Run::unlimited();
    Ok(if exponent >= 0 {
        Rational::from_integer(mantissa.shift_left(exponent as u64))
    } else {
        Rational::new(
            mantissa.clone(),
            Integer::ONE.shift_left((-exponent) as u64),
            &run,
        )?
    })
}

pub(super) fn lower(ball: &Ball) -> Result<Rational, Error> {
    let run = cedar_execution::Run::unlimited();
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent())?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent())?;
    Ok(middle.subtract(&radius, &run)?)
}

pub(super) fn upper(ball: &Ball) -> Result<Rational, Error> {
    let run = cedar_execution::Run::unlimited();
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent())?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent())?;
    Ok(middle.add(&radius, &run)?)
}

/// The input polynomial, read independently of the operation: expanded,
/// then a sum of rational multiples of powers of the variable.
pub(super) fn read_polynomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<IntegerPolynomial>, Error> {
    let expanded = match ctx.call_named("expand", &[Value::Expr(polynomial)])? {
        Value::Expr(expanded) => expanded,
        _ => return Ok(None),
    };
    read_expanded(ctx, expanded, variable)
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
fn read_expanded(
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
    run: &cedar_execution::Run,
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
