//! Independent irreducibility certificates over Q. A prime and lifted
//! monic factors, not a claim about the factorizer's search. Check the
//! modular product, square-freeness and each Frobenius test, then rule
//! out every possible proper integral divisor up to half degree.
use super::internal;
use crate::core::irreducible::{bound, capacity::bounded, field as replay, image, lifted, prime};
use cedar_arithmetic::Integer;
use cedar_execution::Run;
use cedar_kernel::{Ctx, Error};
use cedar_number_theory::Modulus;
use cedar_polynomials::{IntegerPolynomial as Poly, ModularPolynomial as Mod, PolynomialError};

/// If f=gh over Z and a=lc(f)>0 then a*g/lc(g) is integral. Each
/// coefficient is at most 2^deg(g) M(f) ≤ 2^deg(g) ||f||₁ in magnitude
/// (Mahler measure). Use a modulus strictly larger than twice this.
pub fn modulus(f: &Poly, field: Modulus, run: &Run) -> Result<Integer, Error> {
    bound::lift_modulus(
        f.coefficients(),
        field.value(),
        f.degree().unwrap_or(0) / 2,
        run,
    )?
    .ok_or_else(|| {
        Error::new(
            cedar_kernel::ErrorKind::Internal,
            "lifting needs a prime modulus",
        )
    })
}

pub fn centered(f: &Poly, m: &Integer, run: &Run) -> Result<Poly, Error> {
    Ok(lifted::centered(f, m, run)?)
}

struct Hints;

impl replay::FieldHints for Hints {
    fn reduction(
        &self,
        a: &Mod,
        b: &Mod,
        f: &Mod,
        run: &Run,
    ) -> Result<(Mod, Mod), PolynomialError> {
        a.multiply(b, run)?.divide_with_remainder(f, run)
    }

    fn cofactors(&self, f: &Mod, g: &Mod, run: &Run) -> Result<(Mod, Mod), PolynomialError> {
        let (_, a, b) = f.extended_gcd(g, run)?;
        Ok((a, b))
    }
}

/// No factor of degree i ≤ n/2: any such irreducible factor divides
/// X^(p^i)−X. Work modulo f at every step.
fn frobenius(f: &Mod, run: &Run) -> Result<bool, PolynomialError> {
    replay::accepts(
        f,
        &Mod::constant(f.modulus(), 1),
        &Mod::variable(f.modulus()),
        f.modulus().value(),
        f.degree().unwrap_or(0) / 2,
        &Hints,
        run,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Replay {
    Refuted,
    Unproved,
    Proved,
}

pub(crate) fn check(ctx: &Ctx<'_>, f: &Poly, p: u64, parts: &[Poly]) -> Result<Replay, Error> {
    let run = ctx.run();
    let n = f.degree().unwrap_or(0);
    if n == 0 || f.leading_coefficient().is_negative() || f.content(run)? != Integer::ONE {
        return Ok(Replay::Refuted);
    }
    if n == 1 {
        return Ok(if p == 0 && parts.is_empty() {
            Replay::Proved
        } else {
            Replay::Refuted
        });
    }
    // This certificate's prime and lift are untrusted. A witness outside
    // the bounded replay format gives no verdict about the polynomial.
    if !in_proof_scope(f, p, parts) {
        return Ok(Replay::Unproved);
    }
    if !prime::small_prime(p)
        || parts.is_empty()
        || parts.len() > n
        || parts
            .iter()
            .any(|g| g.degree().unwrap_or(0) == 0 || g.leading_coefficient() != Integer::ONE)
        || parts.iter().map(|g| g.degree().unwrap()).sum::<usize>() != n
    {
        return Ok(Replay::Refuted);
    }
    let field = Modulus::new(p).unwrap();
    let image = Mod::from_integer_polynomial(f, field);
    if !image::matches(f, &image, p, run)? || image.degree() != Some(n) {
        return Ok(Replay::Refuted);
    }
    match bounded_verdict(replay::separable(&image, &Hints, run))? {
        Some(true) => (),
        Some(false) => return Ok(Replay::Refuted),
        None => return Ok(Replay::Unproved),
    }
    let m = modulus(f, field, run)?;
    if m.bit_length() > 4096 {
        return Ok(Replay::Unproved);
    }
    for g in parts {
        let reduction = Mod::from_integer_polynomial(g, field);
        if !image::matches(g, &reduction, p, run)? {
            return Ok(Replay::Refuted);
        }
        match bounded_verdict(frobenius(&reduction, run))? {
            Some(true) => (),
            Some(false) => return Ok(Replay::Refuted),
            None => return Ok(Replay::Unproved),
        }
    }
    Ok(
        match bounded_verdict(lifted::accepts(f, parts, &m, n / 2, run))? {
            Some(true) => Replay::Proved,
            Some(false) => Replay::Refuted,
            None => Replay::Unproved,
        },
    )
}

fn bounded_verdict(result: Result<bool, PolynomialError>) -> Result<Option<bool>, Error> {
    match result {
        Ok(verdict) => Ok(Some(verdict)),
        Err(PolynomialError::Undecided) => Ok(None),
        Err(e) => Err(internal(e)),
    }
}

/// The resource envelope of the exact Zassenhaus proof. The
/// pseudo-division budget is smaller on platforms with 32-bit indices.
fn in_proof_scope(f: &Poly, p: u64, parts: &[Poly]) -> bool {
    let limit = if usize::BITS == 64 { 33 } else { 21 };
    p <= 1_000_000
        && f.coefficients().len() <= limit
        && bounded(f, 33, 2048)
        && parts.iter().all(|g| bounded(g, 33, 4096))
}

/// When the public answer does not carry lifts, search for hints and then
/// replay them. Reaching the end of the bounded search proves nothing.
pub(crate) fn proved_with_search(ctx: &Ctx<'_>, f: &Poly) -> Result<bool, Error> {
    if let Some(verdict) = special_proof(f) {
        return Ok(verdict);
    }
    if !in_proof_scope(f, 2, &[]) {
        return Ok(false);
    }
    let f = if f.leading_coefficient().is_negative() {
        f.negate()
    } else {
        f.clone()
    };
    let Some((p, parts)) = super::witness::bounded_witness(ctx, &f)? else {
        return Ok(false);
    };
    Ok(check(ctx, &f, p, &parts)? == Replay::Proved)
}

fn small_coefficients(cs: &[i64]) -> bool {
    cs.iter().all(|v| v.unsigned_abs() <= 1_000_000_000)
}

/// Check a quadratic using a square-root hint. Bound this untrusted
/// calculation as well as the extracted verifier.
fn proved_quadratic(a: i64, b: i64, c: i64) -> bool {
    if !small_coefficients(&[a, b, c]) {
        return false;
    }
    let (x, y, z) = (i128::from(a), i128::from(b), i128::from(c));
    let delta = y * y - 4 * x * z;
    let root = if delta > 0 {
        (delta as u64).isqrt() as i64
    } else {
        0
    };
    crate::core::irreducible::quadratic(a, b, c, root)
}

fn proved_even_quartic(b: i64, c: i64) -> bool {
    // This also bounds b and c before the derived coefficients below.
    if !proved_quadratic(1, b, c) {
        return false;
    }
    if c >= 0 {
        let s = (c as u64).isqrt() as i64;
        if let Some((lo, hi)) = crate::core::irreducible::quartic_square_sides(b, c, s) {
            return proved_quadratic(1, 0, lo) && proved_quadratic(1, 0, hi);
        }
    }
    proved_quadratic(1, 0, -c)
}

/// Try the cheap complete cases before searching for a modular witness.
/// `None` means that these specialized checkers do not cover the input.
fn special_proof(f: &Poly) -> Option<bool> {
    match f.coefficients() {
        [_, a] => Some(!a.is_zero()),
        [c, b, a] => {
            let (a, b, c) = (a.to_i64()?, b.to_i64()?, c.to_i64()?);
            small_coefficients(&[a, b, c]).then(|| proved_quadratic(a, b, c))
        }
        [c, a, b, d, monic] if *monic == Integer::ONE => {
            let (a, b, c, d) = (a.to_i64()?, b.to_i64()?, c.to_i64()?, d.to_i64()?);
            let (b, c) = crate::core::irreducible::quartic_shift(a, b, c, d, -(d / 4))?;
            small_coefficients(&[b, c]).then(|| proved_even_quartic(b, c))
        }
        _ => None,
    }
}
