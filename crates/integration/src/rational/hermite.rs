//! Hermite reduction (the quadratic version, Bronstein, *Symbolic
//! Integration I*, §2.2): `a/d = (g)' + h` with `g` rational and `h` over
//! the square-free part of `d`.

use verin_kernel::Error;

use crate::field::Field;
use crate::polynomial::{self, Pair, Polynomial};

pub(crate) struct Reduced<E> {
    /// The rational part `numerator / denominator`.
    pub(crate) numerator: Polynomial<E>,
    pub(crate) denominator: Polynomial<E>,
    /// What is left: `remaining / squarefree`, `squarefree` square-free.
    pub(crate) remaining: Polynomial<E>,
    pub(crate) squarefree: Polynomial<E>,
}

/// Reduces `a/d`, `d` monic and nonzero.
pub(crate) fn reduce<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    d: &Polynomial<K::Element>,
) -> Result<Reduced<K::Element>, Error> {
    differential(k, a, d, |p| polynomial::derivative(k, p))
}

/// Reduction at normal factors only: gcd(v,Dv)=1 for every square-free v.
/// Multiplicities still come from the formal polynomial derivative.
pub(crate) fn differential<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    d: &Polynomial<K::Element>,
    derive: impl Fn(&Polynomial<K::Element>) -> Result<Polynomial<K::Element>, Error>,
) -> Result<Reduced<K::Element>, Error> {
    let mut a = a.clone();
    let mut d = d.clone();
    let (mut g_numerator, mut g_denominator) =
        (Polynomial::zero(), Polynomial::constant(k, k.one()));
    let factors = polynomial::square_free(k, &d)?;
    for (index, v) in factors.iter().enumerate().skip(1) {
        let i = index + 1;
        if v.degree_or_zero() == 0 {
            continue;
        }
        let v_power = polynomial::power(k, v, i as u32)?;
        let u = polynomial::divide_with_remainder(k, &d, &v_power)?.0;
        let uv_derivative = polynomial::multiply(k, &u, &derive(v)?)?;
        let (inverse, gcd) = polynomial::half_extended_gcd(k, &uv_derivative, v)?;
        if gcd.degree_or_zero() != 0 {
            return Err(crate::internal(
                "Hermite reduction met factors that are not coprime",
            ));
        }
        // Partial numerators in descending pole order. Only the residue
        // class of a modulo v matters when computing b.
        let mut partials = Vec::with_capacity(i - 1);
        for j in (1..i).rev() {
            k.check()?;
            let j_value = k.integer(j as i64)?;
            let residue = polynomial::divide_with_remainder(k, &a, v)?.1;
            let residue = polynomial::divide_with_remainder(
                k,
                &polynomial::multiply(k, &inverse, &residue)?,
                v,
            )?
            .1;
            let b = polynomial::scale(k, &residue, &k.negate(&k.inverse(&j_value)?)?)?;
            // a_next = (a + j b u Dv)/v - u Db.
            let dividend =
                polynomial::subtract(k, &a, &polynomial::multiply(k, &residue, &uv_derivative)?)?;
            a = polynomial::subtract(
                k,
                &polynomial::divide_with_remainder(k, &dividend, v)?.0,
                &polynomial::multiply(k, &u, &derive(&b)?)?,
            )?;
            partials.push(b);
        }
        // Horner's rule puts Σ b_j / v^j over v^(i-1), not over the
        // product of the individual powers. Distinct v are coprime.
        let mut local = Polynomial::zero();
        for b in partials.into_iter().rev() {
            local = polynomial::add(k, &polynomial::multiply(k, &local, v)?, &b)?;
        }
        if !local.is_zero() {
            let (local, denominator) = cancel_pole(k, local, v, i - 1)?;
            if g_numerator.is_zero() {
                g_numerator = local;
                g_denominator = denominator;
            } else {
                g_numerator = polynomial::add(
                    k,
                    &polynomial::multiply(k, &g_numerator, &denominator)?,
                    &polynomial::multiply(k, &local, &g_denominator)?,
                )?;
                g_denominator = polynomial::multiply(k, &g_denominator, &denominator)?;
            }
        }
        d = polynomial::multiply(k, &u, v)?;
    }
    Ok(Reduced {
        numerator: g_numerator,
        denominator: g_denominator,
        remaining: a,
        squarefree: d,
    })
}

/// Reduce a nonzero numerator over a power of a square-free polynomial
/// without a GCD against the expanded power. After removing one layer of
/// common factors, only those factors can occur in the next layer.
fn cancel_pole<K: Field>(
    k: &K,
    mut numerator: Polynomial<K::Element>,
    base: &Polynomial<K::Element>,
    exponent: usize,
) -> Result<Pair<K::Element>, Error> {
    let mut denominator = polynomial::power(k, base, exponent as u32)?;
    let mut support = base.clone();
    for _ in 0..exponent {
        let residue = polynomial::divide_with_remainder(k, &numerator, &support)?.1;
        let common = polynomial::gcd(k, &support, &residue)?;
        if common.degree_or_zero() == 0 {
            break;
        }
        numerator = polynomial::divide_with_remainder(k, &numerator, &common)?.0;
        denominator = polynomial::divide_with_remainder(k, &denominator, &common)?.0;
        support = common;
    }
    Ok((numerator, denominator))
}
