//! The `gcd` checker and the `gcd_cofactors` certificate check.
//!
//! A common divisor is proved by exact division (or, with a certificate,
//! by multiplying the cofactors back). That it is the greatest needs the
//! cofactors to be coprime: proved by a Bézout identity `s*a + t*b = g`
//! when the certificate carries one, by the reference Euclidean algorithm
//! in one variable, or trivially when a cofactor is constant. Otherwise
//! (several variables, no Bézout identity) the level is `Inconclusive`.

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, EvidenceLevel, Expr, Value};

use super::arithmetic::Polynomial;
use super::reading::Atoms;
use super::split;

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
        polynomial(ctx, &atoms, a)?,
        polynomial(ctx, &atoms, b)?,
        polynomial(ctx, &atoms, g)?,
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
            ))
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
        ));
    }
    Ok(match coprime(ctx, &qa, &qb)? {
        Some(true) => EvidenceLevel::CedarProved,
        Some(false) => {
            return Err(refuted(ctx, a, b, g, "a larger common divisor exists"));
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
        let Some(p) = polynomial(ctx, &atoms, e)? else {
            return Ok(EvidenceLevel::Unsupported);
        };
        read.push(p);
    }
    let (pa, pb, pg, pca, pcb) = (&read[0], &read[1], &read[2], &read[3], &read[4]);
    let (Some(back_a), Some(back_b)) = (pg.multiply(pca, ctx)?, pg.multiply(pcb, ctx)?) else {
        return Ok(EvidenceLevel::Inconclusive);
    };
    if &back_a != pa || &back_b != pb {
        return Err(refuted(ctx, a, b, g, "the cofactors do not multiply back"));
    }
    if let Some([_, _]) = bezout {
        let (Some(sa), Some(tb)) = (read[5].multiply(pa, ctx)?, read[6].multiply(pb, ctx)?) else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        return if &sa.add(&tb, ctx)? == pg {
            Ok(EvidenceLevel::CedarProved)
        } else {
            Err(refuted(ctx, a, b, g, "the Bézout identity fails"))
        };
    }
    Ok(match coprime(ctx, pca, pcb)? {
        Some(true) => EvidenceLevel::CedarProved,
        Some(false) => return Err(refuted(ctx, a, b, g, "a larger common divisor exists")),
        None => EvidenceLevel::Inconclusive,
    })
}

/// A polynomial reading (constant denominator, nothing inverted).
fn polynomial(ctx: &Ctx<'_>, atoms: &Atoms, e: Expr) -> Result<Option<Polynomial>, Error> {
    let Some(reading) = atoms.read(ctx, e)? else {
        return Ok(None);
    };
    let Some(denominator) = reading.denominator.constant_value() else {
        return Ok(None);
    };
    if !reading.nonzero.is_empty() || denominator.is_zero() {
        return Ok(None);
    }
    Ok(Some(
        reading.numerator.scale(&denominator.reciprocal()?, ctx)?,
    ))
}

/// Whether two polynomials are coprime: decided when one is a nonzero
/// constant or both use at most one atom (Euclid's algorithm).
fn coprime(ctx: &Ctx<'_>, left: &Polynomial, right: &Polynomial) -> Result<Option<bool>, Error> {
    let nonzero_constant = |p: &Polynomial| p.is_constant() && !p.is_zero();
    if nonzero_constant(left) || nonzero_constant(right) {
        return Ok(Some(true));
    }
    let mut used = left.used_atoms();
    for index in right.used_atoms() {
        if !used.contains(&index) {
            used.push(index);
        }
    }
    if used.len() > 1 {
        return Ok(None);
    }
    let (mut a, mut b) = (left.clone(), right.clone());
    while !b.is_zero() {
        ctx.check()?;
        let Some((_, remainder)) = b.divide(&a, ctx)? else {
            return Ok(None);
        };
        a = b;
        b = remainder;
    }
    Ok(Some(nonzero_constant(&a)))
}

fn refuted(ctx: &Ctx<'_>, a: Expr, b: Expr, g: Expr, why: &str) -> Error {
    let claim = ctx
        .construct_builtin(BuiltinFunction::Tuple, &[a, b, g])
        .unwrap_or(g);
    Error::new(
        ErrorKind::ClaimRefuted {
            claim,
            counterexample: None,
        },
        format!("a greatest common divisor failed its exact check: {why}; this is a bug in Cedar"),
    )
}
