//! Logarithmic integration when the square-free denominator splits over Q.
//! The residue at a simple pole `r` is `a(r)/d′(r)`. Equal residues share
//! the product of their monic linear factors, as in Rothstein–Trager.

use std::collections::BTreeMap;

use verin_kernel::{Ctx, Error, Integer, Rational};
use verin_polynomials::{IntegerPolynomial, RationalPolynomial};

use super::LogarithmTerm;
use crate::field::{ExtensionField, RationalField};
use crate::polynomial::{self, Polynomial};

pub(super) fn terms(
    k: &RationalField<'_, '_>,
    a: &Polynomial<Rational>,
    d: &Polynomial<Rational>,
    derivative: &Polynomial<Rational>,
) -> Result<Option<Vec<LogarithmTerm<Rational>>>, Error> {
    let degree = d.degree_or_zero();
    if !(8..=128).contains(&degree) {
        return Ok(None);
    }
    let run = k.ctx.run();
    let d = RationalPolynomial::new(d.coefficients().to_vec());
    let (_, primitive) = d
        .content_and_primitive_part(run)
        .map_err(crate::polynomial_error)?;
    if !splits_modulo_small_prime(k.ctx, &primitive, degree)? {
        return Ok(None);
    }
    // A completely split modular image is necessary, not sufficient. Keep
    // the speculation bounded, and do not swallow an enclosing interrupt.
    let factors = match primitive.factor(&run.within(std::time::Duration::from_millis(100))) {
        Ok(factors) => factors,
        Err(_) => {
            run.check()?;
            return Ok(None);
        }
    };
    if factors.factors.len() != degree
        || !factors
            .factors
            .iter()
            .all(|(f, m)| f.degree() == Some(1) && *m == 1)
    {
        return Ok(None);
    }
    // This is a speculative shortcut; verify the factors reproduce the
    // complete denominator before using only their residues.
    if !factors
        .check(&primitive, run)
        .map_err(crate::polynomial_error)?
    {
        return Ok(None);
    }
    let a = RationalPolynomial::new(a.coefficients().to_vec());
    let derivative = RationalPolynomial::new(derivative.coefficients().to_vec());
    let mut groups = BTreeMap::<Rational, Polynomial<Rational>>::new();
    for (factor, _) in factors.factors {
        let root = Rational::new(
            factor.coefficient(0).negate(),
            factor.leading_coefficient(),
            run,
        )?;
        let residue = a
            .evaluate(&root, run)?
            .divide(&derivative.evaluate(&root, run)?, run)?;
        if residue.is_zero() {
            continue;
        }
        let factor = Polynomial::new(k, vec![root.negate(), Rational::ONE]);
        let group = groups
            .entry(residue.negate())
            .or_insert_with(|| Polynomial::constant(k, Rational::ONE));
        *group = polynomial::multiply(k, group, &factor)?;
    }
    let mut result = Vec::with_capacity(groups.len());
    for (negative_residue, s) in groups {
        let q = Polynomial::new(k, vec![negative_residue, Rational::ONE]);
        let e = ExtensionField::new(k, &q)?;
        let s = polynomial::map(k, &e, &s, |c| Ok(e.embed(c)))?;
        result.push(LogarithmTerm { q, s });
    }
    Ok(Some(result))
}

/// A degree-preserving image with `degree` distinct roots makes it worth
/// trying the existing rational factorization. Two small primes keep the
/// test cheap even when there are no such primes in the sample.
fn splits_modulo_small_prime(
    ctx: &Ctx<'_>,
    p: &IntegerPolynomial,
    degree: usize,
) -> Result<bool, Error> {
    for prime in [17_u64, 37, 79, 163, 331]
        .into_iter()
        .filter(|&p| p as usize > degree)
        .take(2)
    {
        let modulus = Integer::from_u64(prime);
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients().iter().rev() {
            let (_, residue) = c.divide_floor(&modulus, ctx.run())?;
            coefficients.push(residue.to_i64().expect("small nonnegative residue") as u64);
        }
        if coefficients[0] == 0 {
            continue;
        }
        let mut roots = 0;
        for x in 0..prime {
            let residue = coefficients.iter().fold(0, |r, c| (r * x + c) % prime);
            roots += usize::from(residue == 0);
        }
        if roots == degree {
            return Ok(true);
        }
    }
    Ok(false)
}
