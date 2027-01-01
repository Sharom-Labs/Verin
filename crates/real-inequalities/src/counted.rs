//! The operations on polynomials whose cost can grow without bound, each
//! counted before it starts: by the size of its input and the largest size
//! that its result can have. Nothing large is begun that the limit doesn't
//! allow. A unit is about a nanosecond of an ordinary machine: the factors
//! were fitted to measured times of random dense and sparse polynomials in one
//! to four variables.

use verin_arithmetic::Rational;
use verin_polynomials::{IntegerPolynomial, MultivariateIntegerFactorization, RealInterval};

use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};

/// Work for each word of each term that a result can have. It stands for
/// making the term, and bounds the memory for results that are kept.
const MAKING: u64 = 64;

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

/// The number of monomials with these degrees at most and this total degree
/// at most.
fn monomials(degrees: impl Iterator<Item = u64>, total: u64) -> u64 {
    let (mut in_box, mut in_simplex, mut used) = (1u64, 1u64, 0u64);
    for degree in degrees.filter(|&degree| degree > 0) {
        used += 1;
        in_box = in_box.saturating_mul(1 + degree);
        // The binomial coefficient of (total + used, used), step by step.
        in_simplex = in_simplex.saturating_mul(total.saturating_add(used)) / used;
    }
    in_box.min(in_simplex)
}

/// The largest number of words in all terms together of a polynomial whose
/// terms are products of `left` coefficients of one polynomial and `right`
/// coefficients of the other, both taken in `variable`; `total` bounds its
/// total degree.
fn products(a: &Size, left: u64, b: &Size, right: u64, variable: usize, total: u64) -> u64 {
    let degrees = a.degrees.iter().zip(&b.degrees).enumerate();
    let terms = monomials(
        degrees
            .filter(|(index, _)| *index != variable)
            .map(|(_, (&p, &q))| left * u64::from(p) + right * u64::from(q)),
        total,
    );
    let bits = left
        .saturating_mul(a.norm())
        .saturating_add(right.saturating_mul(b.norm()));
    terms.saturating_mul(1 + bits / 64)
}

pub(crate) fn multiply(
    a: &Polynomial,
    b: &Polynomial,
    work: &Work<'_>,
) -> Result<Polynomial, Stop> {
    let (left, right) = (Size::of(a), Size::of(b));
    let pairs = left.terms.saturating_mul(right.terms);
    let degrees = left.degrees.iter().zip(&right.degrees);
    let made = pairs.min(monomials(
        degrees.map(|(&p, &q)| u64::from(p) + u64::from(q)),
        left.total_degree + right.total_degree,
    ));
    work.polynomials(
        pairs
            .saturating_mul(left.words())
            .saturating_mul(right.words())
            .saturating_add(made.saturating_mul(MAKING * (left.words() + right.words()))),
    )?;
    Ok(a.multiply(b, work.run())?)
}

/// The cost of `steps` steps of division, each of which multiplies a
/// polynomial of `size` by a coefficient of the divisor.
fn division(size: u64, steps: u64, divisor: &Size) -> u64 {
    size.saturating_mul(steps)
        .saturating_mul(divisor.terms)
        .saturating_mul(divisor.words())
        .saturating_add(size.saturating_mul(MAKING))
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
    let total = a.total_degree + steps.saturating_mul(b.total_degree);
    let size = products(&a, 1, &b, steps, variable, total);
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

/// The remainder sequence of polynomials of degrees `m` and `n` multiplies
/// pairs of coefficients that grow up to the size of the result.
fn count_elimination(a: &Size, b: &Size, variable: usize, work: &Work<'_>) -> Result<(), Stop> {
    let (m, n) = (
        u64::from(a.degrees[variable]),
        u64::from(b.degrees[variable]),
    );
    // Each term of the resultant leaves out `m n` factors `x_variable`.
    let total = n
        .saturating_mul(a.total_degree)
        .saturating_add(m.saturating_mul(b.total_degree))
        .saturating_sub(m.saturating_mul(n));
    let size = products(a, n, b, m, variable, total);
    let smaller = m.min(n).max(1);
    work.polynomials(
        size.saturating_mul(size)
            .saturating_mul(smaller * smaller)
            .saturating_div(2)
            .saturating_add(size.saturating_mul(MAKING)),
    )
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
    let degree = size.degrees.iter().copied().max().unwrap_or(0);
    work.polynomials(
        monomials(
            size.degrees.iter().map(|&d| u64::from(d)),
            size.total_degree,
        )
        .saturating_mul(u64::from(degree) + 1)
        .saturating_mul(size.words())
        .saturating_mul(factor),
    )
}

pub(crate) fn factor(
    p: &Polynomial,
    work: &Work<'_>,
) -> Result<MultivariateIntegerFactorization, Stop> {
    count_dense(p, 1024, work)?;
    Ok(p.factor(work.run())?)
}

/// See [`verin_polynomials::MultivariateIntegerPolynomial::square_free_decomposition`].
pub(crate) fn square_free_decomposition(
    p: &Polynomial,
    work: &Work<'_>,
) -> Result<(verin_arithmetic::Integer, Vec<(Polynomial, usize)>), Stop> {
    count_dense(p, 256, work)?;
    Ok(p.square_free_decomposition(work.run())?)
}

/// `p` divided by the greatest common divisor of its coefficients in
/// `variable`, and that divisor.
pub(crate) fn split_content(
    p: &Polynomial,
    variable: usize,
    work: &Work<'_>,
) -> Result<(Polynomial, Polynomial), Stop> {
    count_dense(p, 256, work)?;
    let content = p.content_in(variable, work.run())?;
    if polynomial::constant_value(&content).is_some() {
        return Ok((p.clone(), content));
    }
    Ok((p.divide_exact(&content, work.run())?, content))
}

/// Counts the evaluation of a polynomial at intervals whose ends have these
/// numbers of bits.
pub(crate) fn count_enclosure(
    p: &Polynomial,
    bits: impl Iterator<Item = u64>,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let size = Size::of(p);
    let degrees = size.degrees.iter().map(|&degree| u64::from(degree));
    let largest = degrees.zip(bits).fold(size.bits, |sum, (degree, bits)| {
        sum.saturating_add(degree.saturating_mul(bits))
    });
    let words = 1 + largest / 64;
    work.polynomials(
        size.terms
            .saturating_mul(words.saturating_mul(words).saturating_add(4 * MAKING)),
    )
}

/// The value at a rational point, straight from the terms.
pub(crate) fn value_at(
    p: &Polynomial,
    point: &[&Rational],
    work: &Work<'_>,
) -> Result<Rational, Stop> {
    let run = work.run();
    count_enclosure(
        p,
        point
            .iter()
            .map(|value| value.numerator().bit_length() + value.denominator().bit_length()),
        work,
    )?;
    let mut sum = Rational::ZERO;
    for (monomial, coefficient) in p.terms() {
        let mut term = Rational::from_integer(coefficient.clone());
        for (value, &exponent) in point.iter().zip(monomial.exponents()) {
            if exponent > 0 {
                term = term.multiply(&value.power(i64::from(exponent), run)?, run)?;
            }
        }
        sum = sum.add(&term, run)?;
    }
    Ok(sum)
}

/// Counts `steps` evaluations of a polynomial in one variable at numbers of
/// `bits` bits.
pub(crate) fn count_evaluations(
    p: &IntegerPolynomial,
    bits: u64,
    steps: u64,
    work: &Work<'_>,
) -> Result<(), Stop> {
    let largest = p.coefficients().iter().map(|c| c.bit_length()).max();
    let degree = p.coefficients().len() as u64;
    let words = 1 + (degree.saturating_mul(bits) + largest.unwrap_or(0)) / 64;
    work.polynomials(
        degree
            .saturating_mul(steps)
            .saturating_mul(words)
            .saturating_mul(1 + bits / 64)
            .saturating_mul(MAKING),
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
    count_evaluations(p, 8, degree.saturating_mul(degree).max(16), work)?;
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

/// Counts what it takes to look at a question: its terms, and its degrees,
/// since polynomials are split into all their coefficients.
pub(crate) fn count_question(formula: &Formula, work: &Work<'_>) -> Result<(), Stop> {
    for atom in formula.atoms() {
        let size = Size::of(atom.polynomial());
        work.polynomials(
            size.terms
                .saturating_mul(size.words())
                .saturating_mul(MAKING)
                .saturating_add(size.total_degree.saturating_mul(16 * MAKING)),
        )?;
    }
    Ok(())
}
