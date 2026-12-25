//! A cheap proof that two polynomials have no common factor of positive
//! degree, tried before computing a gcd.
//!
//! Let `g = gcd(a, b)` and, for a variable `v`, let `φ` substitute values
//! modulo a prime for every other variable. With `a = g a'`,
//! `φ(a) = φ(g) φ(a')`; when `φ(a)` keeps the degree of `a` in `v`, so does
//! `φ(g)` (degrees only drop under `φ` and add up under products). `φ(g)`
//! divides both images, so `deg_v g ≤ deg gcd(φ(a), φ(b))`. When that gcd
//! is constant for every variable both use (a variable one of them lacks
//! cannot occur in `g`), `g` has degree zero in every variable: it is an
//! integer. One univariate gcd per variable instead of a multivariate one,
//! which with several variables and high degrees is far slower, and pairs
//! with nothing in common are common (cancelling fractions whose numerator
//! and denominator are already coprime).

use std::{collections::BTreeMap, sync::OnceLock};

use verin_execution::Run;
use verin_number_theory::{Modulus, remainder_u64};

use crate::ModularPolynomial;
use crate::multivariate::variables::degrees;
use crate::primes::{FIRST_PRIME_CANDIDATE, previous_prime};
use crate::{MultivariateIntegerPolynomial, PolynomialError};

/// Whether `a` and `b` are proved to share no factor of positive degree.
/// `false` when they may (a common factor, or an evaluation point that
/// lowers a degree).
pub(crate) fn coprime(
    a: &MultivariateIntegerPolynomial,
    b: &MultivariateIntegerPolynomial,
    run: &Run,
) -> Result<bool, PolynomialError> {
    run.check()?;
    let left_degrees = degrees(a);
    let right_degrees = degrees(b);
    let shared: Vec<_> = left_degrees
        .iter()
        .zip(&right_degrees)
        .map(|(&l, &r)| l.min(r))
        .collect();
    if shared.iter().all(|&degree| degree == 0) {
        return Ok(true);
    }
    // Finding the prime is a primality search: do it once.
    static PRIME: OnceLock<u64> = OnceLock::new();
    let prime = *PRIME.get_or_init(|| {
        let mut candidate = FIRST_PRIME_CANDIDATE;
        previous_prime(&mut candidate)
    });
    let modulus = Modulus::new(prime).expect("a prime is a modulus");
    let evaluation = Evaluation::new(modulus, a.variable_count(), &shared, run)?;
    for (variable, &degree) in shared.iter().enumerate() {
        run.check()?;
        if degree == 0 {
            continue;
        }
        let (left_degree, right_degree) = (left_degrees[variable], right_degrees[variable]);
        if (left_degree.max(right_degree) as usize) < super::super::MAX_SLOTS / 8 {
            let left = evaluation.dense(a, variable, left_degree);
            let right = evaluation.dense(b, variable, right_degree);
            let kept = left.degree() == Some(left_degree as usize)
                || right.degree() == Some(right_degree as usize);
            if !kept || left.gcd_only(&right, run)?.degree() != Some(0) {
                return Ok(false);
            }
        } else {
            // A sparse input can have billions of degrees but only a few
            // terms. Try cheap sparse proofs rather than densifying it.
            let left = evaluation.sparse(a, variable, run)?;
            let right = evaluation.sparse(b, variable, run)?;
            let kept = left.last_key_value().map(|(&d, _)| d) == Some(left_degree)
                || right.last_key_value().map(|(&d, _)| d) == Some(right_degree);
            if !kept || !sparse_coprime(&left, &right, modulus, run)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

struct Evaluation {
    modulus: Modulus,
    points: Vec<u64>,
    powers: Vec<Vec<u64>>,
}

impl Evaluation {
    fn new(
        modulus: Modulus,
        count: usize,
        shared: &[u32],
        run: &Run,
    ) -> Result<Self, PolynomialError> {
        let points = points(modulus, count);
        let mut powers = Vec::with_capacity(count);
        for (&point, &degree) in points.iter().zip(shared) {
            run.check()?;
            if degree == 0 {
                powers.push(Vec::new());
            } else {
                let mut row = Vec::with_capacity(degree.min(256) as usize + 1);
                let mut value = 1;
                for _ in 0..=degree.min(256) {
                    row.push(value);
                    value = modulus.multiply(value, point);
                }
                powers.push(row);
            }
        }
        Ok(Self {
            modulus,
            points,
            powers,
        })
    }

    fn term(
        &self,
        monomial: &crate::Monomial,
        coefficient: &verin_arithmetic::Integer,
        variable: usize,
    ) -> u64 {
        let mut value = remainder_u64(coefficient, self.modulus.value());
        for (index, &exponent) in monomial.exponents().iter().enumerate() {
            if index != variable && exponent != 0 {
                let power = self.powers[index]
                    .get(exponent as usize)
                    .copied()
                    .unwrap_or_else(|| self.modulus.power(self.points[index], u64::from(exponent)));
                value = self.modulus.multiply(value, power);
            }
        }
        value
    }

    fn dense(
        &self,
        p: &MultivariateIntegerPolynomial,
        variable: usize,
        degree: u32,
    ) -> ModularPolynomial {
        let mut coefficients = vec![0; degree as usize + 1];
        for (monomial, coefficient) in p.terms() {
            let slot = &mut coefficients[monomial.exponents()[variable] as usize];
            *slot = self
                .modulus
                .add(*slot, self.term(monomial, coefficient, variable));
        }
        ModularPolynomial::new(self.modulus, coefficients)
    }

    fn sparse(
        &self,
        p: &MultivariateIntegerPolynomial,
        variable: usize,
        run: &Run,
    ) -> Result<Image, PolynomialError> {
        let mut coefficients = BTreeMap::new();
        for (monomial, coefficient) in p.terms() {
            run.check()?;
            let exponent = monomial.exponents()[variable];
            let slot = coefficients.entry(exponent).or_default();
            *slot = self
                .modulus
                .add(*slot, self.term(monomial, coefficient, variable));
        }
        coefficients.retain(|_, value| *value != 0);
        Ok(coefficients)
    }
}

type Image = BTreeMap<u32, u64>;

fn sparse_coprime(
    left: &Image,
    right: &Image,
    field: Modulus,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let (Some((&ld, &lc)), Some((&rd, &rc))) = (left.last_key_value(), right.last_key_value())
    else {
        return Ok(false);
    };
    if ld == 0 || rd == 0 {
        return Ok(true);
    }
    if ld == 1 || rd == 1 {
        let (line, other) = if ld == 1 {
            (left, right)
        } else {
            (right, left)
        };
        let root = field
            .divide(field.negate(line.get(&0).copied().unwrap_or(0)), line[&1])
            .expect("nonzero leading term in a prime field");
        let mut value = 0;
        for (&power, &coefficient) in other {
            run.check()?;
            value = field.add(
                value,
                field.multiply(coefficient, field.power(root, u64::from(power))),
            );
        }
        return Ok(value != 0);
    }
    // Reduce the sparse, high-degree image in the quotient by the
    // smaller one. Repeated squaring only materializes polynomials of
    // degree less than twice the divisor degree, regardless of the gaps.
    if ld.min(rd) <= 256 {
        let (small, large) = if ld <= rd {
            (left, right)
        } else {
            (right, left)
        };
        let mut coefficients = vec![0; ld.min(rd) as usize + 1];
        for (&d, &c) in small {
            coefficients[d as usize] = c;
        }
        let divisor = ModularPolynomial::new(field, coefficients);
        let product =
            |a: &ModularPolynomial, b: &ModularPolynomial| -> Result<_, PolynomialError> {
                Ok(a.multiply(b, run)?.divide_with_remainder(&divisor, run)?.1)
            };
        let mut powers = vec![ModularPolynomial::variable(field)];
        let mut remainder = ModularPolynomial::zero(field);
        // Sparse Horner: advance by the gap, not by the absolute exponent.
        let mut previous = ld.max(rd);
        for (&d, &c) in large.iter().rev().chain(std::iter::once((&0, &0))) {
            run.check()?;
            let mut bits = previous - d;
            previous = d;
            while bits != 0 {
                let i = bits.trailing_zeros() as usize;
                while powers.len() <= i {
                    let last = &powers[powers.len() - 1];
                    powers.push(product(last, last)?);
                }
                remainder = product(&remainder, &powers[i])?;
                bits &= bits - 1;
            }
            remainder = remainder.add(&ModularPolynomial::constant(field, c))?;
        }
        return Ok(divisor.gcd_only(&remainder, run)?.degree() == Some(0));
    }
    // Equal degrees: one fraction-free Euclidean step may already leave a
    // nonzero constant. Compare the nonconstant streams without a new map.
    if ld != rd
        || field.multiply(rc, left.get(&0).copied().unwrap_or(0))
            == field.multiply(lc, right.get(&0).copied().unwrap_or(0))
    {
        return Ok(false);
    }
    let mut a = left.range(1..);
    let mut b = right.range(1..);
    loop {
        run.check()?;
        match (a.next(), b.next()) {
            (None, None) => return Ok(true),
            (Some((p, &l)), Some((q, &r)))
                if p == q && field.multiply(rc, l) == field.multiply(lc, r) => {}
            _ => return Ok(false),
        }
    }
}

/// Fixed pseudo-random points: any point not making a leading coefficient
/// vanish proves the same thing, and one that does only gives up.
fn points(modulus: Modulus, count: usize) -> Vec<u64> {
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    (0..count)
        .map(|_| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            modulus.reduce(state >> 1)
        })
        .collect()
}
