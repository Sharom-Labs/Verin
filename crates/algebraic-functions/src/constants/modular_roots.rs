//! Roots of polynomials in a prime field.

use crate::error::{Error, Result};
use crate::field::{Field, PrimeField};
use crate::polynomial::{self, Polynomial};

/// Below this prime every residue is tried.
const SMALL: u64 = 64;

/// The distinct roots of a nonzero polynomial, in increasing order.
///
/// `gcd(zᵖ − z, f)` is the product of the distinct linear factors. For two
/// of its roots `r ≠ r'` some shift `c` makes just one of `r + c`, `r' + c`
/// a square, so the gcd with `(z + c)^((p − 1)/2) − 1` splits it for some
/// `c < p` (Berlekamp 1970; Cohen 1993, algorithm 1.6.1, here without
/// random choices).
pub(crate) fn modular_roots(field: &PrimeField<'_>, f: &Polynomial<u64>) -> Result<Vec<u64>> {
    if f.is_zero() {
        return Err(Error::InvalidInput("zero has every root"));
    }
    let prime = field.prime();
    let mut roots = Vec::new();
    if prime < SMALL {
        for candidate in 0..prime {
            if polynomial::evaluate(field, f, &candidate)? == 0 {
                roots.push(candidate);
            }
        }
        return Ok(roots);
    }
    if f.is_constant() {
        return Ok(roots);
    }
    let z = Polynomial::monomial(field, 1, 1);
    let frobenius = power_modulo(field, &z, prime, f)?;
    let split = polynomial::gcd(field, f, &polynomial::subtract(field, &frobenius, &z)?)?;
    let mut open = vec![(split, 0)];
    while let Some((g, shift)) = open.pop() {
        field.run().check()?;
        match g.degree_or_zero() {
            0 => {}
            1 => roots.push(field.negate(&g.coefficient(field, 0))?),
            degree => {
                if shift >= prime {
                    return Err(Error::Internal("a product of linear factors did not split"));
                }
                let line = Polynomial::new(field, vec![shift, 1]);
                let half = power_modulo(field, &line, (prime - 1) / 2, &g)?;
                let half = polynomial::subtract(field, &half, &Polynomial::one(field))?;
                let part = polynomial::gcd(field, &g, &half)?;
                if (1..degree).contains(&part.degree_or_zero()) {
                    open.push((polynomial::divide_exact(field, &g, &part)?, shift + 1));
                    open.push((part, shift + 1));
                } else {
                    open.push((g, shift + 1));
                }
            }
        }
    }
    roots.sort_unstable();
    Ok(roots)
}

/// `a^exponent` modulo `m`, which is not constant.
fn power_modulo(
    field: &PrimeField<'_>,
    a: &Polynomial<u64>,
    exponent: u64,
    m: &Polynomial<u64>,
) -> Result<Polynomial<u64>> {
    let mut result = Polynomial::one(field);
    let mut square = polynomial::remainder(field, a, m)?;
    let mut remaining = exponent;
    while remaining > 0 {
        if remaining % 2 == 1 {
            let product = polynomial::multiply(field, &result, &square)?;
            result = polynomial::remainder(field, &product, m)?;
        }
        remaining /= 2;
        if remaining > 0 {
            let product = polynomial::multiply(field, &square, &square)?;
            square = polynomial::remainder(field, &product, m)?;
        }
    }
    Ok(result)
}
