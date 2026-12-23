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

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error, ErrorKind, EvidenceLevel, Expr, IdMap, Value};
use verin_polynomials::{ComplexBox as RationalBox, IntegerPolynomial};

use super::Checks;
use super::evaluate::{Evaluation, Evaluator};

mod certificate;
mod complex;
pub mod irreducible;
pub mod minimal;
pub mod quotient;
pub(crate) mod reading;
mod real;
pub mod ties;
mod tower;
mod trig_relation;
pub mod witness;
pub(crate) mod zero;

pub(crate) use certificate::{check_isolation_payload, indexed_layout, isolation_replay_ready};
use reading::{lower, read_polynomial, upper};

/// The checker's name, as the declarations spell it.
pub const ROOT_COUNTS: &str = "root_counts";
/// The certificate kind recorded by the operations (payload `[p, roots...]`).
pub const ROOT_ISOLATION: &str = "root_isolation";

pub(crate) const CHECKS: Checks = Checks {
    verified: false,
    operations: &[
        ("all_roots", ROOT_COUNTS, Some(check_roots)),
        ("real_roots", ROOT_COUNTS, Some(check_roots)),
        ("root_of", ROOT_COUNTS, Some(check_roots)),
    ],
    certificates: &[(
        ROOT_ISOLATION,
        Some(|ctx, c| check_isolation_payload(ctx, &c.payload)),
    )],
};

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
        Value::List(items) => {
            let mut values = Vec::with_capacity(items.len());
            for item in items {
                let Value::Expr(value) = item else {
                    return Ok(EvidenceLevel::Unsupported);
                };
                values.push(*value);
            }
            values
        }
        _ => return Ok(EvidenceLevel::Unsupported),
    };
    let Some(read) = read_polynomial(ctx, *polynomial, *variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let run = ctx.run();
    let square_free = match read.square_free_part(run) {
        Ok(polynomial) => polynomial,
        Err(verin_polynomials::PolynomialError::Interrupted(interrupt)) => {
            return Err(interrupt.into());
        }
        Err(_) => return Ok(EvidenceLevel::Unsupported),
    };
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
pub(super) fn located(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
    value: Expr,
) -> Result<Option<(RationalBox, bool)>, Error> {
    let run = ctx.run();
    let point = IdMap::default();
    for precision in PRECISIONS {
        let mut evaluator = Evaluator::new(ctx, &point, Some(precision), 0);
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
                real_lower: lower(&found.real, ctx.run())?,
                real_upper: upper(&found.real, ctx.run())?,
                imaginary_lower: lower(&found.imaginary, ctx.run())?,
                imaginary_upper: upper(&found.imaginary, ctx.run())?,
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

pub(super) fn internal(error: verin_polynomials::PolynomialError) -> Error {
    match error {
        verin_polynomials::PolynomialError::Interrupted(i) => i.into(),
        other => Error::new(ErrorKind::Internal, other.to_string()),
    }
}

fn widen(
    area: &RationalBox,
    precision: u64,
    run: &verin_execution::Run,
) -> Result<RationalBox, Error> {
    let epsilon = Rational::new(Integer::ONE, Integer::ONE.shift_left(precision), run)?;
    Ok(RationalBox {
        real_lower: area.real_lower.subtract(&epsilon, run)?,
        real_upper: area.real_upper.add(&epsilon, run)?,
        imaginary_lower: area.imaginary_lower.subtract(&epsilon, run)?,
        imaginary_upper: area.imaginary_upper.add(&epsilon, run)?,
    })
}
