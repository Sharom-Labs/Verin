//! Independent irreducibility certificates over Q. A prime and lifted
//! monic factors, not a claim about the factorizer's search. Check the
//! modular product, square-freeness and each Frobenius test, then rule
//! out every possible proper integral divisor up to half degree.
use super::internal;
use crate::core::irreducible::traversal::{self, Recombination};
use cedar_arithmetic::Integer;
use cedar_execution::Run;
use cedar_kernel::{Ctx, Error};
use cedar_number_theory::{Modulus, is_prime_u64};
use cedar_polynomials::{IntegerPolynomial as Poly, ModularPolynomial as Mod, PolynomialError};

/// If f=gh over Z and a=lc(f)>0 then a*g/lc(g) is integral. Each
/// coefficient is at most 2^deg(g) M(f) ≤ 2^deg(g) ||f||₁ in magnitude
/// (Mahler measure). Use a modulus strictly larger than twice this.
pub fn modulus(f: &Poly, field: Modulus, run: &Run) -> Result<Integer, Error> {
    if field.value() == 1 {
        return Err(Error::new(
            cedar_kernel::ErrorKind::Internal,
            "lifting needs a prime modulus",
        ));
    }
    let mut m = Integer::from_u64(field.value());
    let bound = f
        .coefficients()
        .iter()
        .fold(Integer::ZERO, |s, a| s.add(&a.abs()))
        .shift_left(1 + f.degree().unwrap_or(0) as u64 / 2);
    let prime = m.clone();
    while m <= bound {
        m = m.multiply(&prime, run)?;
    }
    Ok(m)
}

pub fn centered(f: &Poly, m: &Integer, run: &Run) -> Result<Poly, Error> {
    let mut c = Vec::new();
    for x in f.coefficients() {
        c.push(crate::core::irreducible::centered_coefficient(x, m, run)?);
    }
    Ok(Poly::new(c))
}

/// Extended Euclid proposes a unit identity; only the replay decides it.
fn coprime_modular(f: &Mod, g: &Mod, run: &Run) -> Result<bool, PolynomialError> {
    let (_, a, b) = f.extended_gcd(g, run)?;
    crate::core::irreducible::modular_bezout(f, g, &a, &b, run)
}

/// The fast division may propose any quotient and remainder. Replay the
/// actual congruence before relying on it; reduced degree is only for speed.
fn multiply_reduce(a: &Mod, b: &Mod, f: &Mod, run: &Run) -> Result<Option<Mod>, PolynomialError> {
    let (q, r) = a.multiply(b, run)?.divide_with_remainder(f, run)?;
    let matches = crate::core::irreducible::modular_reduction(a, b, f, &q, &r, run)?;
    Ok(matches.then_some(r))
}

/// No factor of degree i ≤ n/2: any such irreducible factor divides
/// X^(p^i)−X. Work modulo f at every step.
fn frobenius(f: &Mod, run: &Run) -> Result<bool, PolynomialError> {
    let x = Mod::variable(f.modulus());
    let mut power = x.clone();
    for _ in 0..f.degree().unwrap_or(0) / 2 {
        let mut a = power;
        let mut k = f.modulus().value();
        power = Mod::constant(f.modulus(), 1);
        while k > 0 {
            if k & 1 != 0 {
                let Some(next) = multiply_reduce(&power, &a, f, run)? else {
                    return Ok(false);
                };
                power = next;
            }
            k >>= 1;
            if k > 0 {
                let Some(next) = multiply_reduce(&a, &a, f, run)? else {
                    return Ok(false);
                };
                a = next;
            }
        }
        if !coprime_modular(f, &power.subtract(&x)?, run)? {
            return Ok(false);
        }
    }
    Ok(true)
}

struct Exclusion<'a> {
    f: &'a Poly,
    m: &'a Integer,
    run: &'a Run,
}

impl Recombination<Poly, Error> for Exclusion<'_> {
    fn check(&self) -> Result<(), Error> {
        self.run.check()?;
        Ok(())
    }

    fn degree(&self, p: &Poly) -> usize {
        p.degree().unwrap_or(0)
    }

    fn extend_and_exclude(&self, product: &Poly, part: &Poly) -> Result<Option<Poly>, Error> {
        let candidate = centered(&product.multiply(part, self.run)?, self.m, self.run)?;
        let (_, remainder) = self
            .f
            .pseudo_divide(&candidate, self.run)
            .map_err(internal)?;
        Ok((!remainder.is_zero()).then_some(candidate))
    }
}

pub(crate) fn check(ctx: &Ctx<'_>, f: &Poly, p: u64, parts: &[Poly]) -> Result<bool, Error> {
    let run = ctx.run();
    let n = f.degree().unwrap_or(0);
    if n == 0 || f.leading_coefficient().is_negative() || f.content(run)? != Integer::ONE {
        return Ok(false);
    }
    if n == 1 {
        return Ok(p == 0 && parts.is_empty());
    }
    if !is_prime_u64(p)
        || parts.is_empty()
        || parts
            .iter()
            .any(|g| g.degree().unwrap_or(0) == 0 || g.leading_coefficient() != Integer::ONE)
        || parts.iter().map(|g| g.degree().unwrap()).sum::<usize>() != n
    {
        return Ok(false);
    }
    let field = Modulus::new(p).unwrap();
    let image = Mod::from_integer_polynomial(f, field);
    if image.degree() != Some(n)
        || !coprime_modular(&image, &image.derivative(), run).map_err(internal)?
    {
        return Ok(false);
    }
    let m = modulus(f, field, run)?;
    let a = Poly::constant(f.leading_coefficient());
    let mut product = a.clone();
    for g in parts {
        if !frobenius(&Mod::from_integer_polynomial(g, field), run).map_err(internal)? {
            return Ok(false);
        }
        product = centered(&product.multiply(g, run)?, &m, run)?;
    }
    if product != *f {
        return Ok(false);
    }
    traversal::excludes(&Exclusion { f, m: &m, run }, parts, &a, n / 2, 0)
}

/// Check a quadratic using a square-root hint. Bound this untrusted
/// calculation as well as the extracted verifier.
fn proved_quadratic(a: i64, b: i64, c: i64) -> bool {
    if [a, b, c].iter().any(|v| v.unsigned_abs() > 1_000_000_000) {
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

/// Only the cases with proved replay may raise evidence. The normalized
/// dense coefficient vector comes from the integer polynomial reader.
pub(crate) fn proved(f: &Poly) -> bool {
    match f.coefficients() {
        [_, a] => !a.is_zero(),
        [c, b, a] => {
            let (Some(a), Some(b), Some(c)) = (a.to_i64(), b.to_i64(), c.to_i64()) else {
                return false;
            };
            proved_quadratic(a, b, c)
        }
        [c, a, b, d, monic] if *monic == Integer::ONE => {
            let (Some(a), Some(b), Some(c), Some(d)) =
                (a.to_i64(), b.to_i64(), c.to_i64(), d.to_i64())
            else {
                return false;
            };
            let Some((b, c)) = crate::core::irreducible::quartic_shift(a, b, c, d, -(d / 4)) else {
                return false;
            };
            proved_even_quartic(b, c)
        }
        _ => false,
    }
}
