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
        for j in (1..i).rev() {
            k.check()?;
            let j_value = k.integer(j as i64)?;
            let target = polynomial::scale(k, &a, &k.negate(&k.inverse(&j_value)?)?)?;
            let (b, c) = solve(k, &uv_derivative, v, &target)?;
            // g += b / v^j
            let v_j = polynomial::power(k, v, j as u32)?;
            g_numerator = polynomial::add(
                k,
                &polynomial::multiply(k, &g_numerator, &v_j)?,
                &polynomial::multiply(k, &b, &g_denominator)?,
            )?;
            g_denominator = polynomial::multiply(k, &g_denominator, &v_j)?;
            // a = -j c - u b'
            a = polynomial::subtract(
                k,
                &polynomial::scale(k, &c, &k.negate(&j_value)?)?,
                &polynomial::multiply(k, &u, &derive(&b)?)?,
            )?;
        }
        d = polynomial::multiply(k, &u, v)?;
    }
    let (numerator, denominator) = super::lowest_terms(k, &g_numerator, &g_denominator)?;
    Ok(Reduced {
        numerator,
        denominator,
        remaining: a,
        squarefree: d,
    })
}

/// `(s, t)` with `s a + t b = c` and `deg s < deg b`, for coprime `a`, `b`.
fn solve<K: Field>(
    k: &K,
    a: &Polynomial<K::Element>,
    b: &Polynomial<K::Element>,
    c: &Polynomial<K::Element>,
) -> Result<Pair<K::Element>, Error> {
    let (s, g) = polynomial::half_extended_gcd(k, a, b)?;
    if g.degree_or_zero() != 0 {
        return Err(crate::internal(
            "Hermite reduction met factors that are not coprime",
        ));
    }
    let s = polynomial::divide_with_remainder(k, &polynomial::multiply(k, &s, c)?, b)?.1;
    let t = polynomial::divide_with_remainder(
        k,
        &polynomial::subtract(k, c, &polynomial::multiply(k, &s, a)?)?,
        b,
    )?
    .0;
    Ok((s, t))
}
