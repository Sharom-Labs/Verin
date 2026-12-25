//! Capelli's criterion for `x^n - q` over Q. If q is a p-th power
//! for a prime p dividing n, find a divisor by a difference of powers.
//! The remaining obstruction is 4 | n and q = -4 r^4 (Sophie Germain).

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::{NumberTheoryError, integer_root};

use super::{IrreducibilityEvidence, Piece};
use crate::{IntegerPolynomial as Poly, PolynomialError};

pub(super) enum Outcome {
    Complete(Vec<Piece>),
    Divisor(Poly),
}

pub(super) fn analyze(input: &Poly, run: &Run) -> Result<Option<Outcome>, PolynomialError> {
    let c = input.coefficients();
    if c.len() <= 2 || c[0].is_zero() {
        return Ok(None);
    }
    let n = c.len() - 1;
    for (index, coefficient) in c[1..n].iter().enumerate() {
        if index.is_multiple_of(256) {
            run.check()?;
        }
        if !coefficient.is_zero() {
            return Ok(None);
        }
    }
    let Ok(degree) = u32::try_from(n) else {
        return Ok(None);
    };
    let q = Rational::new(c[0].negate(), c[n].clone(), run)?;
    if q.abs() == Rational::ONE && n <= 4096 {
        return Ok(Some(Outcome::Complete(roots_of_unity(
            n,
            q.signum() > 0,
            run,
        )?)));
    }
    let check = |prime: u32| -> Result<Option<Poly>, PolynomialError> {
        if let Some(r) = rational_root(&q, prime, run)? {
            let step = n / prime as usize;
            let mut d = vec![Integer::ZERO; step + 1];
            d[0] = r.numerator().negate();
            d[step] = r.denominator().clone();
            return Ok(Some(Poly::new(d)));
        }
        Ok(None)
    };
    let mut remaining = degree;
    let mut prime = 2;
    while prime <= remaining / prime {
        run.check()?;
        if remaining.is_multiple_of(prime) {
            if let Some(divisor) = check(prime)? {
                return Ok(Some(Outcome::Divisor(divisor)));
            }
            while remaining.is_multiple_of(prime) {
                remaining /= prime;
            }
        }
        prime += if prime == 2 { 1 } else { 2 };
    }
    if remaining > 1
        && let Some(divisor) = check(remaining)?
    {
        return Ok(Some(Outcome::Divisor(divisor)));
    }
    if n.is_multiple_of(4) && q.signum() < 0 {
        let quarter = Rational::new(Integer::ONE, Integer::from_i64(4), run)?;
        if let Some(r) = rational_root(&q.negate().multiply(&quarter, run)?, 4, run)? {
            let a = r.denominator();
            let b = r.numerator();
            let step = n / 4;
            let mut d = vec![Integer::ZERO; 2 * step + 1];
            d[0] = b.multiply(b, run)?.shift_left(1);
            d[step] = a.multiply(b, run)?.shift_left(1);
            d[2 * step] = a.multiply(a, run)?;
            return Ok(Some(Outcome::Divisor(Poly::new(d).primitive_part(run)?)));
        }
    }
    Ok(Some(Outcome::Complete(vec![(
        input.clone(),
        IrreducibilityEvidence::Binomial,
    )])))
}

fn rational_root(q: &Rational, index: u32, run: &Run) -> Result<Option<Rational>, PolynomialError> {
    if q.signum() < 0 && index.is_multiple_of(2) {
        return Ok(None);
    }
    let exact = |value: &Integer| {
        if *value == Integer::ONE || *value == Integer::from_i64(-1) {
            return Ok(Some(value.clone()));
        }
        if u64::from(index) >= value.bit_length() {
            return Ok(None);
        }
        match integer_root(value, index, run) {
            Ok((value, exact)) => Ok(exact.then_some(value)),
            Err(NumberTheoryError::Interrupted(interrupt)) => Err(interrupt.into()),
            Err(_) => Err(PolynomialError::Undecided),
        }
    };
    let Some(num) = exact(q.numerator())? else {
        return Ok(None);
    };
    let Some(den) = exact(q.denominator())? else {
        return Ok(None);
    };
    Ok(Some(Rational::new(num, den, run)?))
}

fn roots_of_unity(n: usize, positive: bool, run: &Run) -> Result<Vec<Piece>, PolynomialError> {
    let order = if positive { n } else { 2 * n };
    let mut cyclotomics: Vec<(usize, Poly)> = Vec::new();
    for d in 1..=order {
        run.check()?;
        if !order.is_multiple_of(d) {
            continue;
        }
        let mut coefficients = vec![Integer::ZERO; d + 1];
        coefficients[0] = Integer::from_i64(-1);
        coefficients[d] = Integer::ONE;
        let mut primitive = Poly::new(coefficients);
        for (m, p) in &cyclotomics {
            if d.is_multiple_of(*m) {
                primitive = primitive.divide_exact(p, run)?;
            }
        }
        cyclotomics.push((d, primitive));
    }
    Ok(cyclotomics
        .into_iter()
        .filter(|(d, _)| positive || !n.is_multiple_of(*d))
        .map(|(index, p)| (p, IrreducibilityEvidence::Cyclotomic { index }))
        .collect())
}
