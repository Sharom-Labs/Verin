//! Rioboo's conversion of `i log((A + iB)/(A − iB))` into a sum of
//! arctangents of polynomials, free of the spurious jumps of
//! `2 arctan(A/B)` (Bronstein, *Symbolic Integration I*, §2.8,
//! `LogToAtan`).

use cedar_kernel::{Error, Expr};

use super::Builder;
use crate::field::Field;
use crate::polynomial::{self, Polynomial};

/// `[(nᵢ, dᵢ)]` with `(Σ 2 arctan(nᵢ/dᵢ))' = (i log((a + ib)/(a − ib)))'`.
pub(crate) fn log_to_arctangent<L: Field>(
    l: &L,
    a: &Polynomial<L::Element>,
    b: &Polynomial<L::Element>,
) -> Result<Vec<(Polynomial<L::Element>, Polynomial<L::Element>)>, Error> {
    let (mut a, mut b) = (a.clone(), b.clone());
    let mut pairs = Vec::new();
    loop {
        l.check()?;
        if b.is_zero() {
            return Ok(pairs);
        }
        let (_, remainder) = polynomial::divide_with_remainder(l, &a, &b)?;
        if remainder.is_zero() {
            pairs.push((a, b));
            return Ok(pairs);
        }
        if a.degree_or_zero() < b.degree_or_zero() {
            let negated = polynomial::negate(l, &b)?;
            b = a;
            a = negated;
            continue;
        }
        // b d − a c = g.
        let (d, c, g) = polynomial::extended_gcd(l, &b, &polynomial::negate(l, &a)?)?;
        let numerator = polynomial::add(
            l,
            &polynomial::multiply(l, &a, &d)?,
            &polynomial::multiply(l, &b, &c)?,
        )?;
        pairs.push((numerator, g));
        a = d;
        b = c;
    }
}

/// `Σ 2 arctan(nᵢ(x)/dᵢ(x))`, coefficients written by `coefficient`.
pub(crate) fn sum<E: Clone + PartialEq + std::fmt::Debug>(
    builder: &Builder<'_, '_>,
    pairs: &[(Polynomial<E>, Polynomial<E>)],
    mut coefficient: impl FnMut(&E) -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(pairs.len());
    for (numerator, denominator) in pairs {
        let mut write = |p: &Polynomial<E>| -> Result<Expr, Error> {
            let mut coefficients = Vec::with_capacity(p.coefficients().len());
            for c in p.coefficients() {
                coefficients.push(coefficient(c)?);
            }
            builder.polynomial_at(&coefficients, builder.variable)
        };
        let n = write(numerator)?;
        let d = write(denominator)?;
        let argument = builder.divide(n, d)?;
        let arctangent = builder.function("arctan", argument)?;
        terms.push(builder.multiply(&[builder.integer(2)?, arctangent])?);
    }
    builder.add(&terms)
}
