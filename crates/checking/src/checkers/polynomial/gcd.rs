//! The `gcd` checker and the `gcd_cofactors` certificate check.
//!
//! A common divisor is proved by exact division (or, with a certificate,
//! by multiplying the cofactors back). That it is the greatest needs the
//! cofactors to be coprime: proved by a Bézout identity `s*a + t*b = g`
//! when the certificate carries one, or by [`coprime`] (Euclid's algorithm
//! in one symbol, specializations in several). Otherwise the level is
//! `Inconclusive`.
//!
//! A gcd is unique only up to a constant factor, so the claimed
//! normalization is checked too (R2 in docs/design/checker-extraction.md):
//! with `L` the lcm of the inputs' denominators, `L g` and the cofactors
//! have Gaussian-integer coefficients and the cofactors' contents are
//! coprime, so `L g` carries exactly the gcd of the contents of `L a` and
//! `L b`; and the leading coefficient (lexicographic, in the engine's
//! generator order) has a positive real part and a nonnegative imaginary
//! part.

use cedar_arithmetic::Rational;
use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, Value};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::content;
use super::coprime::coprime;
use super::identity::CertificatePolynomials;
use super::reading::Atoms;
use super::split;
use crate::core::algebra::{self, Cofactors};

/// `gcd(a, b) = g`.
pub(crate) fn check_gcd(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(a), Value::Expr(b)], Value::Expr(g)) = (inputs, output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let (a, _) = split(ctx, *a)?;
    let (b, _) = split(ctx, *b)?;
    let (g, _) = split(ctx, *g)?;
    let atoms = Atoms::of(ctx, &[a, b, g])?;
    let (Some(pa), Some(pb), Some(pg)) = (
        atoms.polynomial(ctx, a)?,
        atoms.polynomial(ctx, b)?,
        atoms.polynomial(ctx, g)?,
    ) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if pg.is_zero() {
        return if pa.is_zero() && pb.is_zero() {
            Ok(EvidenceLevel::CedarProved)
        } else {
            Err(refuted(
                ctx,
                a,
                b,
                g,
                "zero is not their greatest common divisor",
            )?)
        };
    }
    let (Some((qa, ra)), Some((qb, rb))) = (pg.divide(&pa, ctx)?, pg.divide(&pb, ctx)?) else {
        return Ok(EvidenceLevel::Inconclusive);
    };
    if !ra.is_zero() || !rb.is_zero() {
        return Err(refuted(
            ctx,
            a,
            b,
            g,
            "the result does not divide both arguments",
        )?);
    }
    Ok(match coprime(ctx, &atoms.list, &qa, &qb)? {
        Some(true) => normalized(ctx, &atoms, [&pa, &pb, &pg, &qa, &qb], || {
            refuted(ctx, a, b, g, "the result is not normalized")
        })?,
        Some(false) => {
            return Err(refuted(ctx, a, b, g, "a larger common divisor exists")?);
        }
        None => EvidenceLevel::Inconclusive,
    })
}

/// A `gcd_cofactors` payload: `[a, b, g, a / g, b / g]`, optionally followed
/// by Bézout coefficients `[s, t]` with `s*a + t*b = g`.
pub(crate) fn check_gcd_payload(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<EvidenceLevel, Error> {
    let (Some(&[a, b, g, _, _]), bezout) = (payload.get(..5), payload.get(5..)) else {
        return Ok(EvidenceLevel::Failed);
    };
    let atoms = Atoms::of(ctx, payload)?;
    let mut read = Vec::with_capacity(payload.len());
    for &e in payload {
        let Some(p) = atoms.polynomial(ctx, e)? else {
            return Ok(EvidenceLevel::Unsupported);
        };
        read.push(p);
    }
    let (pa, pb, pg, pca, pcb) = (&read[0], &read[1], &read[2], &read[3], &read[4]);
    let has_witness = match bezout {
        Some([]) => false,
        Some([_, _]) => true,
        _ => return Ok(EvidenceLevel::Failed),
    };
    let algebra = CertificatePolynomials(atoms.list.len());
    let mut packed = Vec::with_capacity(read.len());
    for p in &read {
        let Some(p) = algebra.pack(ctx, p)? else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        packed.push(p);
    }
    let cofactors = Cofactors {
        a: &packed[0],
        b: &packed[1],
        gcd: &packed[2],
        a_cofactor: &packed[3],
        b_cofactor: &packed[4],
    };
    let witness = has_witness.then(|| (&packed[5], &packed[6]));
    match algebra::gcd_cofactors(&algebra, cofactors, witness, ctx.run())? {
        Some(true) => {}
        Some(false) => {
            return Err(refuted(
                ctx,
                a,
                b,
                g,
                "the multiply-back or Bézout identity fails",
            )?);
        }
        None => return Ok(EvidenceLevel::Inconclusive),
    }
    if has_witness {
        return normalized(ctx, &atoms, [pa, pb, pg, pca, pcb], || {
            refuted(ctx, a, b, g, "the result is not normalized")
        });
    }
    Ok(match coprime(ctx, &atoms.list, pca, pcb)? {
        Some(true) => normalized(ctx, &atoms, [pa, pb, pg, pca, pcb], || {
            refuted(ctx, a, b, g, "the result is not normalized")
        })?,
        Some(false) => return Err(refuted(ctx, a, b, g, "a larger common divisor exists")?),
        None => EvidenceLevel::Inconclusive,
    })
}

/// `CedarProved` when `g`, a gcd of `a` and `b` with cofactors `qa` and
/// `qb`, is normalized as claimed (see the module notes); refuted
/// otherwise, since the gcd is unique once normalized.
fn normalized(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    [a, b, g, qa, qb]: [&Polynomial; 5],
    refuted: impl FnOnce() -> Result<Error, Error>,
) -> Result<EvidenceLevel, Error> {
    if g.is_zero() {
        return Ok(EvidenceLevel::CedarProved);
    }
    let scale = Gaussian::real(Rational::from_integer(content::denominator(ctx, &[a, b])?));
    let scaled = g.scale(&scale, ctx)?;
    let lead = content::leading(ctx, &atoms.list, g).unwrap_or(Gaussian::ZERO);
    if content::integral(&scaled)
        && content::integral(qa)
        && content::integral(qb)
        && content::coprime_contents(ctx, &[qa, qb])?
        && lead.real.signum() > 0
        && lead.imaginary.signum() >= 0
    {
        Ok(EvidenceLevel::CedarProved)
    } else {
        Err(refuted()?)
    }
}

fn refuted(ctx: &Ctx<'_>, a: Expr, b: Expr, g: Expr, why: &str) -> Result<Error, Error> {
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &[a, b, g])?;
    Ok(Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!("a greatest common divisor failed its exact check: {why}; this is a bug in Cedar"),
    ))
}
