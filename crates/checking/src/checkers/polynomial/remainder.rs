//! The `pseudo_remainder` checker and the `pseudo_division` certificate.
//!
//! For degrees `m >= n` in the main variable, `prem(a, b)` is the unique
//! `r` of degree below `n` with `lc(b)^(m - n + 1) a = q b + r` for some
//! polynomial `q` (unique because `lc(b)` is not a zero divisor); for
//! `m < n` it is `a`. A certificate carrying `q` is checked by multiplying
//! out. Without one, fraction-free elimination proposes a quotient for
//! the same extracted check. Sampling alone never proves the claim.

use verin_kernel::{Ctx, Error, EvidenceLevel, Expr, Value};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::identity::CertificatePolynomials;
use super::split;
use super::variable::{Expected, InVariable, decide, refuted_exactly};
use crate::core::algebra::{self, Pseudo};

/// `pseudo_remainder(a, b, variable) = r`.
pub(crate) fn check_pseudo_remainder(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(a), Value::Expr(b), Value::Expr(variable)], Value::Expr(r)) =
        (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let claim = || super::tuple_claim(ctx, inputs, output);
    check(ctx, *a, *b, *variable, *r, None, claim)
}

/// A `pseudo_division` payload: `[a, b, variable, r, q]`.
pub(crate) fn check_pseudo_division_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let &[a, b, variable, r, q] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let claim = || ctx.claim_call(verin_kernel::BuiltinFunction::Tuple, payload);
    check(ctx, a, b, variable, r, Some(q), claim)
}

fn check(
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    variable: Expr,
    r: Expr,
    q: Option<Expr>,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (a_value, mut given) = split(ctx, a)?;
    let (b_value, b_guards) = split(ctx, b)?;
    given.extend(b_guards);
    let (r_value, _) = split(ctx, r)?;
    let mut roots = vec![a_value, b_value, r_value];
    roots.extend(q);
    let Some(reading) = InVariable::new(ctx, &roots, variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (Some(pa), Some(pb)) = (
        reading.polynomial(ctx, a_value)?,
        reading.polynomial(ctx, b_value)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Some(n) = reading.degree(&pb) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    // Both degrees enter the claim (R1 in docs/design/checker-extraction.md).
    if !reading.degree_shown(ctx, &pa)? || !reading.degree_shown(ctx, &pb)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let m = reading.degree(&pa);
    let supplied = q.is_some();
    let proposed = match q {
        Some(q) => reading.polynomial(ctx, q)?,
        None if m.is_some_and(|m| m >= n) => {
            let mut q = Polynomial::constant(reading.width(), Gaussian::ZERO);
            // At step k, Q' = lc(b) Q + top(r) X^(k-n).
            remainder(
                ctx,
                &reading.coefficients(&pa),
                &reading.coefficients(&pb),
                &Polynomial::is_zero,
                |shift, top, lead| {
                    let Some(scaled) = q.multiply(lead, ctx)? else {
                        return Ok(false);
                    };
                    q = scaled.add(&top.shift(reading.variable, shift as u32), ctx)?;
                    Ok(true)
                },
            )?
            .map(|_| q)
        }
        None => Some(Polynomial::constant(reading.width(), Gaussian::ZERO)),
    };
    if let Some(q) = proposed {
        // A bad or unsupported quotient is not a certificate for a correct
        // remainder. In particular do not fall back to remainder-only replay.
        let (_, r_guards) = split(ctx, r)?;
        if !(r_guards.iter().all(|g| given.contains(g))
            && given.iter().all(|g| r_guards.contains(g)))
            || reading.loses_domain(ctx, r_value)?
        {
            return Ok(EvidenceLevel::Inconclusive);
        }
        let answer = match m {
            Some(m) if m >= n => by_quotient(ctx, &reading, &pa, &pb, r_value, &q, (m, n))?,
            _ => short_quotient(ctx, &reading, &pa, r_value, &q)?,
        };
        match answer {
            Some(true) => return Ok(EvidenceLevel::VerinProved),
            Some(false) if supplied && reading.atoms.only_symbols(ctx)? => {
                return Err(refuted_exactly(claim()?, "a pseudo-division"));
            }
            _ => {}
        }
    }
    if supplied {
        return Ok(EvidenceLevel::Inconclusive);
    }
    let (a_coefficients, b_coefficients) = (reading.coefficients(&pa), reading.coefficients(&pb));
    let claimed = Expected {
        reading: &reading,
        results: vec![r],
        given,
        roots: vec![a, b, r],
    };
    let x = reading.variable;
    decide(
        ctx,
        &claimed,
        None,
        |values| {
            let at = |coefficients: &[Polynomial]| -> Result<Vec<Gaussian>, Error> {
                coefficients
                    .iter()
                    .map(|c| c.evaluate(values, ctx))
                    .collect()
            };
            let (a_values, b_values) = (at(&a_coefficients)?, at(&b_coefficients)?);
            let coefficients = match m {
                Some(m) if m >= n => {
                    let Some(r) =
                        remainder(ctx, &a_values, &b_values, &Gaussian::is_zero, |_, _, _| {
                            Ok(true)
                        })?
                    else {
                        return Ok(None);
                    };
                    r
                }
                _ => a_values,
            };
            let run = ctx.run();
            let mut value = Gaussian::ZERO;
            for coefficient in coefficients.iter().rev() {
                value = value.multiply(&values[x], run)?.add(coefficient, run)?;
            }
            Ok(Some(vec![value]))
        },
        claim,
        "a pseudo-remainder",
    )
    .map(super::super::sampled_evidence)
}

fn short_quotient(
    ctx: &Ctx<'_>,
    reading: &InVariable,
    a: &Polynomial,
    r: Expr,
    q: &Polynomial,
) -> Result<Option<bool>, Error> {
    let Some(r) = reading.polynomial(ctx, r)? else {
        return Ok(None);
    };
    let algebra = CertificatePolynomials(reading.width());
    let (Some(a), Some(r), Some(q)) = (
        algebra.pack(ctx, a)?,
        algebra.pack(ctx, &r)?,
        algebra.pack(ctx, q)?,
    ) else {
        return Ok(None);
    };
    Ok(Some(algebra::short_pseudo(&algebra, &a, &r, &q)))
}

/// `lc(b)^e a = q b + r` and `deg r < deg b`, exactly; `None` when too
/// large or `r` is not a polynomial.
fn by_quotient(
    ctx: &Ctx<'_>,
    reading: &InVariable,
    a: &Polynomial,
    b: &Polynomial,
    r: Expr,
    q: &Polynomial,
    (m, n): (usize, usize),
) -> Result<Option<bool>, Error> {
    let Some(pr) = reading.polynomial(ctx, r)? else {
        return Ok(None);
    };
    if reading.degree(&pr).is_some_and(|degree| degree >= n) {
        return Ok(reading.degree_shown(ctx, &pr)?.then_some(false));
    }
    let Some(lead) = reading.coefficients(b).pop() else {
        return Ok(None);
    };
    let remainder_degree = reading.degree(&pr).map(|d| d as u64);
    let algebra = CertificatePolynomials(reading.width());
    let (Some(a), Some(b), Some(lead), Some(pr), Some(pq)) = (
        algebra.pack(ctx, a)?,
        algebra.pack(ctx, b)?,
        algebra.pack(ctx, &lead)?,
        algebra.pack(ctx, &pr)?,
        algebra.pack(ctx, q)?,
    ) else {
        return Ok(None);
    };
    let claim = Pseudo {
        dividend: &a,
        divisor: &b,
        leading: &lead,
        remainder: &pr,
        quotient: &pq,
        dividend_degree: m as u64,
        divisor_degree: n as u64,
        remainder_degree,
    };
    Ok(algebra::pseudo_division(&algebra, claim, ctx.run())?)
}

/// What pseudo-division needs of a coefficient ring.
pub(crate) trait Coefficient: Clone {
    fn times(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Option<Self>, Error>;
    fn minus(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Self, Error>;
}

impl Coefficient for Polynomial {
    fn times(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Option<Self>, Error> {
        self.multiply(other, ctx)
    }
    fn minus(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        self.add(&other.negate(), ctx)
    }
}

impl Coefficient for Gaussian {
    fn times(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Option<Self>, Error> {
        Ok(Some(self.multiply(other, ctx.run())?))
    }
    fn minus(&self, other: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        Ok(self.subtract(other, ctx.run())?)
    }
}

/// The pseudo-remainder's coefficients for `a` of degree `m >= n` and `b`
/// of degree `n` (coefficients lowest first, formal degrees: the leading
/// ones may vanish at a point): `m - n + 1` steps
/// `r <- lc(b) r - r_k x^(k-n) b`, `k = m, ..., n`. `None` when too large.
pub(crate) fn remainder<T: Coefficient>(
    ctx: &Ctx<'_>,
    a: &[T],
    b: &[T],
    is_zero: &dyn Fn(&T) -> bool,
    mut step: impl FnMut(usize, &T, &T) -> Result<bool, Error>,
) -> Result<Option<Vec<T>>, Error> {
    let n = b.len() - 1;
    let lead = &b[n];
    let mut r = a.to_vec();
    for k in (n..a.len()).rev() {
        ctx.check()?;
        let top = r[k].clone();
        if !step(k - n, &top, lead)? {
            return Ok(None);
        }
        for (index, entry) in r.iter_mut().enumerate().take(k + 1) {
            let Some(mut next) = entry.times(lead, ctx)? else {
                return Ok(None);
            };
            if index >= k - n && !is_zero(&top) {
                let Some(removed) = top.times(&b[index - (k - n)], ctx)? else {
                    return Ok(None);
                };
                next = next.minus(&removed, ctx)?;
            }
            *entry = next;
        }
        r.truncate(k);
    }
    Ok(Some(r))
}
