//! Rational functions at `±∞`: the degrees and leading coefficients of the
//! numerator and denominator, read as polynomials over the Gaussian
//! rationals (exactly, independently of the engine's expansions).

use verin_kernel::{Ctx, Error, EvidenceLevel, Expr};

use super::{Expected, Problem, matches_outcome, refuted};
use crate::checkers::closed::{self, Request};
use crate::checkers::evaluate::Evaluation;
use crate::checkers::gaussian::Gaussian;
use crate::checkers::polynomial::arithmetic::Polynomial;
use crate::checkers::polynomial::reading::Atoms;
use crate::core::closed::Exact;

/// The leading coefficient and degree of `p` in the atom `index`; `None`
/// for zero or a coefficient that is not a number.
fn leading(p: &Polynomial, index: usize) -> Option<(Gaussian, usize)> {
    let coefficients = p.coefficients_in(index);
    let degree = coefficients.len().checked_sub(1)?;
    Some((coefficients[degree].constant_value()?, degree))
}

pub(super) fn check(
    ctx: &Ctx<'_>,
    problem: &Problem,
    direction: i8,
    result: Expr,
    claim: Expr,
) -> Result<EvidenceLevel, Error> {
    let atoms = Atoms::of(ctx, &[problem.expression, problem.variable])?;
    let (Some(index), 1) = (atoms.index_of(problem.variable), atoms.list.len()) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(fraction) = atoms.read(ctx, problem.expression)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some((top, m)), Some((bottom, n))) = (
        leading(&fraction.numerator, index),
        leading(&fraction.denominator, index),
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let ratio = top.divide(&bottom, ctx.run())?;
    let expected = if m < n {
        Expected::Value(Evaluation::Value(Gaussian::ZERO))
    } else if m == n {
        Expected::Value(Evaluation::Value(ratio.clone()))
    } else if ratio.is_real() {
        let sign = ratio.real.signum() as i8;
        let parity = if (m - n) % 2 == 1 { direction } else { 1 };
        Expected::Infinite(sign * parity)
    } else {
        Expected::ComplexInfinity
    };
    if let Expected::Value(Evaluation::Value(value)) = &expected {
        if closed::proves(ctx, &Request::Value(value, result))? {
            return super::jets::finite(ctx, problem, result);
        }
        return match closed::evaluate(ctx, result)? {
            Exact::Number(_) => Err(refuted(claim)),
            _ if super::infinity_sign(ctx, result)?.is_some() => Err(refuted(claim)),
            _ => Ok(EvidenceLevel::Unsupported),
        };
    }
    if matches_outcome(ctx, &expected, result)? {
        super::jets::pole(ctx, problem, m - n, &ratio, &expected)
    } else {
        Err(refuted(claim))
    }
}
