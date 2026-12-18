//! First try the proved sparse germ checker, testing the finite answer
//! directly or using a candidate pole from the sparse series reader.
//! The numerical fallback reads the input as `N/D`
//! (the factors with negative integer exponents form `D`), each analytic at
//! the point along the path, so `N(a + t) = Σ n_k t^k` and
//! `D(a + t) = Σ d_k t^k` by Taylor's theorem. With `n_m` and `d_n` the
//! first coefficients that are not exactly zero, the limit is `0` for
//! `m > n`, `n_m/d_n` for `m = n`, and a pole of order `n - m` otherwise
//! (its direction from the sign of `n_m/d_n`). Zero coefficients must be
//! exact; a nonzero one may be a box that excludes zero. A jet that is
//! undefined anywhere up to the order (a branch point, an essential
//! singularity, a cut the path leaves) says nothing.

use verin_kernel::IdMap;

use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Integer, NodeView};

use super::{Expected, Problem, matches_outcome, refuted};
use crate::checkers::closed;
use crate::checkers::compare::{Agreement, agreement};
use crate::checkers::derivatives::series::{pole_hint, scaled};
use crate::checkers::derivatives::taylor::Taylor;
use crate::checkers::evaluate::{Evaluation, Evaluator};
use crate::checkers::gaussian::Gaussian;
use crate::core::closed::Exact;
use crate::core::jet::{self, Direction};

/// Jet orders tried: a higher one only when the lower finds no nonzero
/// coefficient.
const ORDERS: [usize; 2] = [6, 24];
/// Box precisions tried (`None`: exact only).
const PRECISIONS: [Option<u64>; 3] = [None, Some(128), Some(512)];

/// The first coefficient of a jet that is not exactly zero.
enum Lowest {
    At(usize),
    /// Every coefficient up to the order is exactly zero.
    Beyond,
    /// A box that may be zero: more precision may decide.
    Undecided,
    /// The jet is undefined: the factor is not analytic there.
    Undefined,
}

fn lowest(jet: &[Evaluation]) -> Lowest {
    let mut found = None;
    for (index, coefficient) in jet.iter().enumerate() {
        match coefficient {
            Evaluation::Undefined => return Lowest::Undefined,
            // Exact-only evaluation reports what needs boxes as unknown.
            Evaluation::Unknown => return Lowest::Undecided,
            _ if found.is_some() => {}
            Evaluation::Value(exact) if exact.is_zero() => {}
            Evaluation::Value(_) => found = Some(index),
            Evaluation::Approximate(value) => {
                if value.real.contains_zero() && value.imaginary.contains_zero() {
                    // A box of radius zero at zero is exactly zero.
                    if value.real.is_exact() && value.imaginary.is_exact() {
                        continue;
                    }
                    return Lowest::Undecided;
                }
                found = Some(index);
            }
            Evaluation::Undecided => return Lowest::Undecided,
        }
    }
    found.map_or(Lowest::Beyond, Lowest::At)
}

/// `N` and `D` with `e = N/D`.
fn split(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Expr), Error> {
    let factors = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![e],
    };
    let (mut top, mut bottom) = (Vec::new(), Vec::new());
    for factor in factors {
        if let NodeView::Call {
            function,
            arguments: &[base, exponent],
        } = ctx.view(factor)?
            && function == BuiltinFunction::Power.id()
            && let NodeView::Integer(n) = ctx.view(exponent)?
            && let Some(n) = n.to_i64()
            && n < 0
            && let Some(m) = n.checked_neg()
        {
            let positive = ctx.integer(Integer::from_i64(m))?;
            bottom.push(ctx.power(base, positive)?);
        } else {
            top.push(factor);
        }
    }
    let product = |factors: Vec<Expr>| -> Result<Expr, Error> {
        match factors.as_slice() {
            [] => ctx.integer(Integer::ONE),
            [single] => Ok(*single),
            _ => ctx.construct_builtin(BuiltinFunction::Multiply, &factors),
        }
    };
    Ok((product(top)?, product(bottom)?))
}

/// `Some(Some(sign))` for a real value, `Some(None)` for one certainly not
/// real, `None` when undecided.
fn real_sign(value: &Evaluation) -> Option<Option<i8>> {
    match value {
        Evaluation::Value(exact) if exact.imaginary.is_zero() => {
            Some(Some(exact.real.signum() as i8))
        }
        Evaluation::Value(_) => Some(None),
        Evaluation::Approximate(value) => {
            if !value.imaginary.contains_zero() {
                return Some(None);
            }
            // A box can't prove the imaginary part zero.
            None
        }
        _ => None,
    }
}

pub(super) fn check(
    ctx: &Ctx<'_>,
    problem: &Problem,
    result: Expr,
    claim: Expr,
) -> Result<EvidenceLevel, Error> {
    let NodeView::Symbol(variable) = ctx.view(problem.variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Exact::Number(point) = closed::evaluate(ctx, problem.to)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if problem.real_path() && !point.imaginary.is_zero() {
        return Ok(EvidenceLevel::Unsupported);
    }
    // Try an extracted proof before the numerical evaluator. Even the
    // order, cancellation and pole direction from the hint are rechecked.
    if matches!(closed::evaluate(ctx, result)?, Exact::Number(_)) {
        if finite(ctx, problem, result)? == EvidenceLevel::VerinProved {
            return Ok(EvidenceLevel::VerinProved);
        }
    } else if let Some((n, c)) = pole_hint(ctx, problem.expression, problem.variable, problem.to)? {
        let sign = c.is_real().then(|| c.real.signum() as i8);
        let expected = problem.pole(n as i64, sign);
        if pole(ctx, problem, n, &c, &expected)? == EvidenceLevel::VerinProved {
            return if matches_outcome(ctx, &expected, result)? {
                Ok(EvidenceLevel::VerinProved)
            } else {
                Err(refuted(claim))
            };
        }
    }
    let (top, bottom) = split(ctx, problem.expression)?;
    let mut at = IdMap::default();
    at.insert(variable, point);
    for precision in PRECISIONS {
        for order in ORDERS {
            let mut evaluator = Evaluator::new(ctx, &at, precision, 0);
            let mut taylor = Taylor::new(problem.variable, order, problem.real_path());
            let numerator: Vec<Evaluation> = taylor.coefficients(&mut evaluator, top)?;
            let denominator: Vec<Evaluation> = taylor.coefficients(&mut evaluator, bottom)?;
            let (m, n) = match (lowest(&numerator), lowest(&denominator)) {
                (Lowest::Undefined, _) | (_, Lowest::Undefined) => {
                    return Ok(EvidenceLevel::Unsupported);
                }
                (Lowest::At(m), Lowest::At(n)) => (m, n),
                (Lowest::Undecided, _) | (_, Lowest::Undecided) => break,
                _ => continue,
            };
            if m > n {
                let zero = Expected::Value(Evaluation::Value(Gaussian::ZERO));
                return compare(ctx, &mut evaluator, &zero, result, claim, precision);
            }
            let reciprocal = evaluator.apply(
                BuiltinFunction::Power.id(),
                vec![
                    denominator[n].clone(),
                    Evaluation::Value(Gaussian::from_i64(-1)),
                ],
            )?;
            let ratio = evaluator.apply(
                BuiltinFunction::Multiply.id(),
                vec![numerator[m].clone(), reciprocal],
            )?;
            if m == n {
                let expected = Expected::Value(ratio);
                match compare(ctx, &mut evaluator, &expected, result, claim, precision)? {
                    EvidenceLevel::Inconclusive => break,
                    level => return Ok(level),
                }
            }
            let Some(direction) = real_sign(&ratio) else {
                break;
            };
            let expected = problem.pole((n - m) as i64, direction);
            return if matches_outcome(ctx, &expected, result)? {
                Ok(EvidenceLevel::NumericallyChecked)
            } else {
                Err(refuted(claim))
            };
        }
    }
    Ok(EvidenceLevel::Unsupported)
}

/// A finite expected value against the claim: `Inconclusive` asks for
/// more precision.
fn compare(
    ctx: &Ctx<'_>,
    evaluator: &mut Evaluator<'_, '_>,
    expected: &Expected,
    result: Expr,
    claim: Expr,
    precision: Option<u64>,
) -> Result<EvidenceLevel, Error> {
    let Expected::Value(value) = expected else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let claimed = evaluator.value(result)?;
    if !matches!(claimed, Evaluation::Value(_) | Evaluation::Approximate(_)) {
        // An infinity or a nonexistence where the leading terms give a
        // value refutes; anything else can't be evaluated here.
        let infinite = super::infinity_sign(ctx, result)?.is_some()
            || super::is_call_of(ctx, result, "no_limit")?
            || matches!(ctx.view(result)?, NodeView::Call { function, .. }
                if function == BuiltinFunction::ComplexInfinity.id());
        return if infinite {
            Err(refuted(claim))
        } else if claimed == Evaluation::Undecided {
            Ok(EvidenceLevel::Inconclusive)
        } else {
            Ok(EvidenceLevel::Unsupported)
        };
    }
    let working = precision.unwrap_or(128);
    Ok(match agreement(value, &claimed, working, ctx.run())? {
        Agreement::Equal | Agreement::Consistent => EvidenceLevel::NumericallyChecked,
        Agreement::Different => return Err(refuted(claim)),
        Agreement::Undecided => EvidenceLevel::Inconclusive,
    })
}

fn level(proved: bool) -> EvidenceLevel {
    if proved {
        EvidenceLevel::VerinProved
    } else {
        EvidenceLevel::NumericallyChecked
    }
}

pub(super) fn finite(ctx: &Ctx<'_>, p: &Problem, result: Expr) -> Result<EvidenceLevel, Error> {
    let Some(e) = scaled(ctx, p.expression, p.variable, p.to, i64::from(p.side), 0)? else {
        return Ok(level(false));
    };
    Ok(level(closed::finite_jet(ctx, &e, result)?))
}

/// Signed poles on the left use z=a-x, so the proposed coefficient
/// changes sign for odd order. The extracted checker verifies it again.
pub(super) fn pole(
    ctx: &Ctx<'_>,
    p: &Problem,
    n: usize,
    c: &Gaussian,
    expected: &Expected,
) -> Result<EvidenceLevel, Error> {
    let verify = |side: i8, sign: i8| -> Result<bool, Error> {
        let Some(e) = scaled(ctx, p.expression, p.variable, p.to, i64::from(side), n)? else {
            return Ok(false);
        };
        let dir = match sign {
            1 => Direction::Positive,
            -1 => Direction::Negative,
            _ => Direction::Unsigned,
        };
        let neg = side < 0 || super::infinity_sign(ctx, p.to)? == Some(-1);
        let lead = if neg && n % 2 == 1 {
            c.negate()
        } else {
            c.clone()
        };
        match jet::pole(&e, n, &lead, &dir, ctx.run()) {
            Err(verin_arithmetic::ArithmeticError::NotDetermined) => Ok(false),
            v => Ok(v?),
        }
    };
    Ok(level(match expected {
        Expected::Value(_) => false,
        Expected::ComplexInfinity => verify(p.side, 0)?,
        Expected::NoLimit { left, right } => verify(-1, *left)? && verify(1, *right)?,
        Expected::Infinite(s) if p.side == 0 && super::infinity_sign(ctx, p.to)?.is_none() => {
            verify(-1, *s)? && verify(1, *s)?
        }
        Expected::Infinite(s) => verify(p.side, *s)?,
    }))
}
