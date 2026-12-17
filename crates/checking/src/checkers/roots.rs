//! The `root_counts` checker of `root_of`, `all_roots`, and `real_roots`.
//!
//! Independent of the root search: the polynomial is read again from the
//! input, each result value is evaluated to a guaranteed box (root values
//! through their constant enclosures, radicals through box arithmetic), and
//! Sturm's count (real boxes) or the winding count (complex boxes) of the
//! polynomial's square-free part must find a root in every box, in root
//! order. A box without a root refutes the result. Level:
//! `numerically_checked` (the boxes are guaranteed, but a value inside an
//! isolating box is shown equal to the root only up to the box's width).

use std::collections::HashMap;

use cedar_arithmetic::{Ball, Integer, Rational};
use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, NodeView, Value};
use cedar_polynomials::{ComplexBox as RationalBox, IntegerPolynomial};

use super::evaluate::{Evaluation, Evaluator};

/// The checker's name, as the declarations spell it.
pub const ROOT_COUNTS: &str = "root_counts";
/// The certificate kind recorded by the operations (payload `[p, roots...]`).
pub const ROOT_ISOLATION: &str = "root_isolation";

const PRECISIONS: [u64; 4] = [32, 64, 128, 256];

pub(crate) fn check_roots(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(polynomial)), Some(Value::Expr(variable))) =
        (inputs.first(), inputs.get(1))
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let values: Vec<Expr> = match output {
        Value::Expr(value) => vec![*value],
        Value::List(items) => items
            .iter()
            .filter_map(|item| match item {
                Value::Expr(value) => Some(*value),
                _ => None,
            })
            .collect(),
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let Some(read) = read_polynomial(ctx, *polynomial, *variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let run = ctx.run();
    let square_free = read
        .square_free_part(run)
        .map_err(|error| Error::new(ErrorKind::Internal, error.to_string()))?;
    let mut previous: Option<(Rational, bool)> = None;
    for &value in &values {
        let Some((area, real)) = located(ctx, &square_free, value)? else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        // Real roots come first, ascending: a real value never follows a
        // non-real one, and real boxes never move left.
        if let Some((lower, was_real)) = &previous
            && real
            && (!was_real || area.real_upper < *lower)
        {
            return Err(refuted(value, "the roots are not in root order"));
        }
        previous = Some((area.real_lower.clone(), real));
    }
    Ok(EvidenceLevel::NumericallyChecked)
}

/// `claim`: the result value found wrong.
fn refuted(claim: Expr, what: &str) -> Error {
    Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!("root_counts: {what}"),
    )
}

/// The value's box and whether it is real, once a root is found in it;
/// `None` when undecided at every precision. Raises `ClaimRefuted` when a
/// box holds no root.
fn located(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    value: Expr,
) -> Result<Option<(RationalBox, bool)>, Error> {
    let run = ctx.run();
    let point = HashMap::new();
    for precision in PRECISIONS {
        let mut evaluator = Evaluator::new(ctx, &point, Some(precision));
        let area = match evaluator.value(value)? {
            Evaluation::Value(exact) => {
                let area = RationalBox {
                    real_lower: exact.real.clone(),
                    real_upper: exact.real.clone(),
                    imaginary_lower: exact.imaginary.clone(),
                    imaginary_upper: exact.imaginary.clone(),
                };
                if exact.imaginary.is_zero() {
                    let sign = polynomial.sign_at(&exact.real, run).map_err(internal)?;
                    if sign != 0 {
                        return Err(refuted(value, "a rational result is not a root"));
                    }
                    return Ok(Some((area, true)));
                }
                // Gaussian rational: refine to a tiny box below.
                widen(&area, precision, run)?
            }
            Evaluation::Approximate(found) => RationalBox {
                real_lower: lower(&found.real)?,
                real_upper: upper(&found.real)?,
                imaginary_lower: lower(&found.imaginary)?,
                imaginary_upper: upper(&found.imaginary)?,
            },
            _ => continue,
        };
        let real = area.imaginary_lower.is_zero() && area.imaginary_upper.is_zero();
        let count = if real {
            polynomial
                .real_root_count(Some(&area.real_lower), Some(&area.real_upper), run)
                .map_err(internal)?
        } else {
            polynomial
                .complex_root_count(&area, run)
                .map_err(internal)?
        };
        match count {
            Some(0) => return Err(refuted(value, "a result's box holds no root")),
            Some(_) => return Ok(Some((area, real))),
            None => continue,
        }
    }
    Ok(None)
}

fn internal(error: cedar_polynomials::PolynomialError) -> Error {
    Error::new(ErrorKind::Internal, error.to_string())
}

fn widen(
    area: &RationalBox,
    precision: u64,
    run: &cedar_execution::Run,
) -> Result<RationalBox, Error> {
    let epsilon = Rational::new(Integer::ONE, Integer::ONE.shift_left(precision), run)?;
    Ok(RationalBox {
        real_lower: area.real_lower.subtract(&epsilon, run)?,
        real_upper: area.real_upper.add(&epsilon, run)?,
        imaginary_lower: area.imaginary_lower.subtract(&epsilon, run)?,
        imaginary_upper: area.imaginary_upper.add(&epsilon, run)?,
    })
}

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

fn lower(ball: &Ball) -> Result<Rational, Error> {
    let run = cedar_execution::Run::unlimited();
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent())?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent())?;
    Ok(middle.subtract(&radius, &run)?)
}

fn upper(ball: &Ball) -> Result<Rational, Error> {
    let run = cedar_execution::Run::unlimited();
    let middle = dyadic(ball.midpoint().mantissa(), ball.midpoint().exponent())?;
    let radius = dyadic(ball.radius().mantissa(), ball.radius().exponent())?;
    Ok(middle.add(&radius, &run)?)
}

/// The input polynomial, read independently of the operation: expanded,
/// then a sum of rational multiples of powers of the variable.
fn read_polynomial(
    ctx: &Ctx<'_>,
    polynomial: Expr,
    variable: Expr,
) -> Result<Option<IntegerPolynomial>, Error> {
    let expanded = match ctx.call_named("expand", &[Value::Expr(polynomial)])? {
        Value::Expr(expanded) => expanded,
        _ => return Ok(None),
    };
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

fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}
