//! The operations on polynomials whose cost can grow without bound, each
//! counted before it starts: by the size of its input and the largest size
//! that its result can have. Nothing large is begun that the limit doesn't
//! allow, so the same numbers bound the memory.

use verin_polynomials::{IntegerPolynomial, MultivariateIntegerFactorization, RealInterval};

use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};

/// What the cost of an operation depends on.
struct Size {
    terms: u64,
    /// Of the largest coefficient.
    bits: u64,
    total_degree: u64,
    degrees: Vec<u32>,
}

impl Size {
    fn of(p: &Polynomial) -> Size {
        let mut degrees = vec![0; p.variable_count()];
        let mut bits = 0;
        for (monomial, coefficient) in p.terms() {
            bits = bits.max(coefficient.bit_length());
            for (degree, &exponent) in degrees.iter_mut().zip(monomial.exponents()) {
                *degree = (*degree).max(exponent);
            }
        }
        Size {
            terms: p.terms().len() as u64,
            bits,
            total_degree: p.total_degree().unwrap_or(0),
            degrees,
        }
    }

    fn words(&self) -> u64 {
        1 + self.bits / 64
    }

    /// Logarithm of a bound on the sum of the absolute values of the
    /// coefficients.
    fn norm(&self) -> u64 {
        self.bits + u64::from(self.terms.checked_ilog2().unwrap_or(0)) + 1
    }
}

/// The largest number of terms, and of words in them, of a polynomial whose
/// terms are products of `left` coefficients of one polynomial and `right`
/// coefficients of the other, both taken in `variable`.
fn products(a: &Size, left: u64, b: &Size, right: u64, variable: usize) -> u64 {
    let total = left
        .saturating_mul(a.total_degree)
        .saturating_add(right.saturating_mul(b.total_degree));
    let (mut in_box, mut in_simplex, mut used) = (1u64, 1u64, 0u64);
    for (index, (&p, &q)) in a.degrees.iter().zip(&b.degrees).enumerate() {
        if index == variable || p.max(q) == 0 {
            continue;
        }
        used += 1;
        in_box = in_box.saturating_mul(1 + left * u64::from(p) + right * u64::from(q));
        // The binomial coefficient of (total + used, used), step by step.
        in_simplex = in_simplex.saturating_mul(total.saturating_add(used)) / used;
    }
    let bits = left
        .saturating_mul(a.norm())
        .saturating_add(right.saturating_mul(b.norm()));
    in_box.min(in_simplex).saturating_mul(1 + bits / 64)
}

pub(crate) fn multiply(
    a: &Polynomial,
    b: &Polynomial,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    let words = Size::of(a).words().saturating_mul(Size::of(b).words());
    let terms = (a.terms().len() as u64).saturating_mul(b.terms().len() as u64);
    work.polynomials(terms.saturating_mul(words))?;
    Ok(a.multiply(b, work.run())?)
}

/// The cost of `steps` steps of division, each of which multiplies a
/// polynomial of `size` by a coefficient of the divisor.
fn division(size: u64, steps: u64, divisor: &Size) -> u64 {
    size.saturating_mul(steps)
        .saturating_mul(divisor.terms)
        .saturating_mul(divisor.words())
}

fn count_pseudo_division(
    p: &Polynomial,
    divisor: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let (a, b) = (Size::of(p), Size::of(divisor));
    let (high, low) = (a.degrees[variable], b.degrees[variable]);
    if high < low {
        return Ok(());
    }
    let steps = u64::from(high - low) + 1;
    let size = products(&a, 1, &b, steps, variable);
    work.polynomials(division(size, steps, &b))
}

/// See [`verin_polynomials::MultivariateIntegerPolynomial::pseudo_remainder`].
pub(crate) fn pseudo_remainder(
    p: &Polynomial,
    divisor: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    count_pseudo_division(p, divisor, variable, work)?;
    Ok(p.pseudo_remainder(divisor, variable, work.run())?)
}

pub(crate) fn pseudo_quotient(
    p: &Polynomial,
    divisor: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    count_pseudo_division(p, divisor, variable, work)?;
    Ok(p.pseudo_divide(divisor, variable, work.run())?.0)
}

/// The remainder sequence of polynomials of degrees `m` and `n` takes about
/// `m + n` steps of division for each of the smaller degree.
fn count_elimination(a: &Size, b: &Size, variable: usize, work: &Work<'_>) -> Result<(), Stop> {
    let (m, n) = (
        u64::from(a.degrees[variable]),
        u64::from(b.degrees[variable]),
    );
    let size = products(a, n, b, m, variable);
    work.polynomials(size.saturating_mul((m + n).saturating_mul(m.min(n).max(1))))
}

pub(crate) fn resultant(
    p: &Polynomial,
    q: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    count_elimination(&Size::of(p), &Size::of(q), variable, work)?;
    Ok(p.resultant(q, variable, work.run())?)
}

/// The discriminant of a polynomial of degree two or more in `variable`, and
/// `None` for a smaller degree, where no two roots can meet.
pub(crate) fn discriminant(
    p: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<Option<Polynomial>, Stop> {
    let size = Size::of(p);
    if size.degrees[variable] < 2 {
        return Ok(None);
    }
    count_elimination(&size, &size, variable, work)?;
    Ok(p.discriminant(variable, work.run())?)
}

/// The cost of a greatest common divisor or a factorization, by the size of
/// the dense polynomial.
fn count_dense(p: &Polynomial, factor: u64, work: &Work<'_>) -> Result<(), Stop> {
    let size = Size::of(p);
    let (mut in_box, mut in_simplex, mut used, mut degree) = (1u64, 1u64, 0u64, 1u64);
    for &exponent in size.degrees.iter().filter(|&&exponent| exponent > 0) {
        used += 1;
        degree = degree.max(u64::from(exponent));
        in_box = in_box.saturating_mul(1 + u64::from(exponent));
        in_simplex = in_simplex.saturating_mul(size.total_degree.saturating_add(used)) / used;
    }
    work.polynomials(
        in_box
            .min(in_simplex)
            .saturating_mul(degree)
            .saturating_mul(size.words())
            .saturating_mul(factor),
    )
}

pub(crate) fn factor(
    p: &Polynomial,
    work: &Work<'_>,
) -> Result<MultivariateIntegerFactorization, Stop> {
    count_dense(p, 64, work)?;
    Ok(p.factor(work.run())?)
}

/// See [`verin_polynomials::MultivariateIntegerPolynomial::square_free_decomposition`].
pub(crate) fn square_free_decomposition(
    p: &Polynomial,
    work: &Work<'_>,
) -> Result<(verin_arithmetic::Integer, Vec<(Polynomial, usize)>), Stop> {
    count_dense(p, 16, work)?;
    Ok(p.square_free_decomposition(work.run())?)
}

/// `p` divided by the greatest common divisor of its coefficients in
/// `variable`, and that divisor.
pub(crate) fn split_content(
    p: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<(Polynomial, Polynomial), Stop> {
    count_dense(p, 4, work)?;
    let content = p.content_in(variable, work.run())?;
    if polynomial::constant_value(&content).is_some() {
        return Ok((p.clone(), content));
    }
    Ok((p.divide_exact(&content, work.run())?, content))
}

/// Cost of work on a polynomial in one variable with `bits` bits in each
/// number.
pub(crate) fn count_line(
    p: &IntegerPolynomial,
    bits: u64,
    steps: u64,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let largest = p.coefficients().iter().map(|c| c.bit_length()).max();
    let words = 1 + (bits + largest.unwrap_or(0)) / 64;
    work.polynomials(
        (p.coefficients().len() as u64)
            .saturating_mul(steps)
            .saturating_mul(words),
    )
}

/// The distinct real roots of `p`, ascending, with the irreducible factor
/// that has each.
pub(crate) fn real_roots(
    p: &IntegerPolynomial,
    work: &Work<'_>,
) -> Result<Vec<(RealInterval, IntegerPolynomial)>, Stop> {
    let run = work.run();
    let degree = p.coefficients().len() as u64;
    count_line(p, 8 * degree, degree.saturating_mul(degree).max(16), work)?;
    let square_free = p.square_free_part(run)?;
    let intervals = square_free.isolate_real_roots(run)?;
    if intervals.is_empty() {
        return Ok(Vec::new());
    }
    let factors = square_free.factor(run)?.factors;
    let mut roots = Vec::with_capacity(intervals.len());
    for interval in intervals {
        // Exactly one factor has the one root, hence changes sign. An exact
        // root needs none.
        let mut owner = &square_free;
        for (factor, _) in &factors {
            if factor.sign_at(&interval.lower, run)? != factor.sign_at(&interval.upper, run)? {
                owner = factor;
                break;
            }
        }
        roots.push((interval, owner.clone()));
    }
    Ok(roots)
}
