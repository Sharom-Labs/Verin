//! The `gcd` checker and the `gcd_cofactors` certificate check.
//!
//! The native divisions, Euclidean search and specialization can refute
//! or propose, never prove. Replay both products and a Bézout identity
//! in the extracted checker. Nonzero cofactors with disjoint variable
//! supports need only the products (`Algebra.gcd_disjoint`).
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
            // Both inputs and all coefficients in the identity are zero.
            replay(
                ctx,
                &atoms,
                [&pa, &pb, &pg, &pg, &pg],
                Some((&pg, &pg)),
                || refuted(ctx, a, b, g, "invalid zero gcd"),
            )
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
    replay(ctx, &atoms, [&pa, &pb, &pg, &qa, &qb], None, || {
        refuted(ctx, a, b, g, "invalid greatest common divisor")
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
    let witness = match bezout {
        Some([]) => None,
        Some([_, _]) => Some((&read[5], &read[6])),
        _ => return Ok(EvidenceLevel::Failed),
    };
    replay(
        ctx,
        &atoms,
        [&read[0], &read[1], &read[2], &read[3], &read[4]],
        witness,
        || refuted(ctx, a, b, g, "invalid gcd or cofactors"),
    )
}

/// Extended division only proposes witnesses. No termination or correctness
/// assumption about a multivariate division order enters the verdict.
fn propose(
    ctx: &Ctx<'_>,
    width: usize,
    p: &Polynomial,
    q: &Polynomial,
) -> Result<Option<(Polynomial, Polynomial)>, Error> {
    let one = Polynomial::constant(width, Gaussian::ONE);
    let zero = Polynomial::constant(width, Gaussian::ZERO);
    let mut u = (p.clone(), one.clone(), zero.clone());
    let mut v = (q.clone(), zero, one);
    for _ in 0..128 {
        if let Some(c) = u.0.constant_value().filter(|c| !c.is_zero()) {
            let k = Gaussian::ONE.divide(&c, ctx.run())?;
            return Ok(Some((u.1.scale(&k, ctx)?, u.2.scale(&k, ctx)?)));
        }
        let Some((d, r)) = v.0.divide(&u.0, ctx)? else {
            break;
        };
        let (Some(l), Some(t)) = (d.multiply(&v.1, ctx)?, d.multiply(&v.2, ctx)?) else {
            break;
        };
        let w = (r, u.1.add(&l.negate(), ctx)?, u.2.add(&t.negate(), ctx)?);
        (u, v) = (v, w);
    }
    Ok(None)
}

fn replay(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    inputs: [&Polynomial; 5],
    supplied: Option<(&Polynomial, &Polynomial)>,
    invalid: impl FnOnce() -> Result<Error, Error>,
) -> Result<EvidenceLevel, Error> {
    let width = atoms.list.len();
    let algebra = CertificatePolynomials(width);
    let [_, _, _, p, q] = inputs;
    let generated;
    let mut all = inputs.to_vec();
    let mut complete = true;
    if let Some((s, t)) = supplied {
        all.extend([s, t]);
    } else if !atoms.only_symbols(ctx)? || p.is_zero() || q.is_zero() || {
        let used = q.used_atoms();
        p.used_atoms().iter().any(|i| used.contains(i))
    } {
        generated = propose(ctx, width, p, q)?;
        if let Some((s, t)) = &generated {
            all.extend([s, t]);
        } else {
            complete = false;
        }
    }
    let mut packed = Vec::with_capacity(all.len());
    for item in all {
        let Some(pair) = algebra.pack(ctx, item)? else {
            return Ok(EvidenceLevel::Inconclusive);
        };
        packed.push(pair);
    }
    let cofactors = Cofactors {
        a: &packed[0],
        b: &packed[1],
        gcd: &packed[2],
        a_cofactor: &packed[3],
        b_cofactor: &packed[4],
    };
    let witness = (packed.len() == 7).then(|| (&packed[5], &packed[6]));
    match algebra::gcd_cofactors(&algebra, cofactors, witness, ctx.run())? {
        Some(false) => Err(invalid()?),
        Some(true) if complete => normalized(ctx, atoms, inputs, invalid),
        Some(true) if coprime(ctx, &atoms.list, p, q)? == Some(false) => Err(invalid()?),
        _ => Ok(EvidenceLevel::Inconclusive),
    }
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
