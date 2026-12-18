//! Contents over the integers and the Gaussian integers, and the leading
//! coefficient in the engine's order: what a gcd's normalization is
//! checked with (R2 in docs/design/checker-extraction.md).

use cedar_arithmetic::Integer;
use cedar_kernel::{Ctx, Error, Expr};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;

/// The least common multiple of the denominators of every coefficient's
/// real and imaginary parts.
pub(crate) fn denominator(ctx: &Ctx<'_>, polynomials: &[&Polynomial]) -> Result<Integer, Error> {
    let run = ctx.run();
    let mut lcm = Integer::ONE;
    for p in polynomials {
        for (_, c) in p.terms() {
            for part in [&c.real, &c.imaginary] {
                let d = part.denominator();
                let common = lcm.gcd(d, run)?;
                lcm = lcm.divide_floor(&common, run)?.0.multiply(d, run)?;
            }
        }
    }
    Ok(lcm)
}

/// Whether every coefficient is a Gaussian integer.
pub(crate) fn integral(p: &Polynomial) -> bool {
    p.terms()
        .all(|(_, c)| c.real.is_integer() && c.imaginary.is_integer())
}

/// Whether the coefficients of `polynomials`, all Gaussian integers, have
/// a unit as their gcd (`1` for integers; `±1`, `±i` for Gaussian ones).
pub(crate) fn coprime_contents(ctx: &Ctx<'_>, polynomials: &[&Polynomial]) -> Result<bool, Error> {
    let mut gcd = (Integer::ZERO, Integer::ZERO);
    for p in polynomials {
        for (_, c) in p.terms() {
            let value = (c.real.numerator().clone(), c.imaginary.numerator().clone());
            gcd = gaussian_gcd(ctx, gcd, value)?;
            if is_unit(&gcd) {
                return Ok(true);
            }
        }
    }
    Ok(is_unit(&gcd))
}

type GaussianInteger = (Integer, Integer);

fn is_unit((a, b): &GaussianInteger) -> bool {
    let one = |n: &Integer| n.abs() == Integer::ONE;
    (one(a) && b.is_zero()) || (a.is_zero() && one(b))
}

/// A gcd of two Gaussian integers, by Euclid's algorithm with the
/// quotient rounded to the nearest Gaussian integer (each remainder's norm
/// is at most half the divisor's).
fn gaussian_gcd(
    ctx: &Ctx<'_>,
    mut a: GaussianInteger,
    mut b: GaussianInteger,
) -> Result<GaussianInteger, Error> {
    let run = ctx.run();
    while !(b.0.is_zero() && b.1.is_zero()) {
        ctx.check()?;
        // a / b = a * conj(b) / N(b).
        let norm = b.0.multiply(&b.0, run)?.add(&b.1.multiply(&b.1, run)?);
        let real = a.0.multiply(&b.0, run)?.add(&a.1.multiply(&b.1, run)?);
        let imaginary = a.1.multiply(&b.0, run)?.subtract(&a.0.multiply(&b.1, run)?);
        let (q0, q1) = (
            nearest(ctx, &real, &norm)?,
            nearest(ctx, &imaginary, &norm)?,
        );
        // r = a - q b.
        let product = (
            q0.multiply(&b.0, run)?.subtract(&q1.multiply(&b.1, run)?),
            q0.multiply(&b.1, run)?.add(&q1.multiply(&b.0, run)?),
        );
        let remainder = (a.0.subtract(&product.0), a.1.subtract(&product.1));
        a = b;
        b = remainder;
    }
    Ok(a)
}

/// `n / d` rounded to a nearest integer, for `d > 0`: `floor((2n + d) / 2d)`.
fn nearest(ctx: &Ctx<'_>, n: &Integer, d: &Integer) -> Result<Integer, Error> {
    let run = ctx.run();
    let two = Integer::from_i64(2);
    let numerator = n.multiply(&two, run)?.add(d);
    Ok(numerator.divide_floor(&d.multiply(&two, run)?, run)?.0)
}

/// The leading coefficient of nonzero `p` in the lexicographic order of
/// the atoms sorted canonically (`ctx.compare`), the order of the engine's
/// generators.
pub(crate) fn leading(ctx: &Ctx<'_>, atoms: &[Expr], p: &Polynomial) -> Option<Gaussian> {
    let mut order: Vec<usize> = (0..atoms.len()).collect();
    order.sort_by(|&i, &j| ctx.compare(atoms[i], atoms[j]));
    p.terms()
        .max_by(|(a, _), (b, _)| order.iter().map(|&k| a[k]).cmp(order.iter().map(|&k| b[k])))
        .map(|(_, c)| c.clone())
}
