//! Root order for non-real roots: by real part, then by the magnitude of
//! the imaginary part, the conjugate with negative imaginary part first.
//!
//! Real parts of distinct roots are compared by refining their boxes until
//! the real ranges separate. Equal real parts never separate, so each round
//! also tests the simplest rational `c` in the overlap: if both roots lie on
//! the line `Re z = c` (a common zero of the real and imaginary parts of
//! `p(c + i s)` inside each box), the real parts are equal. After a few
//! rounds the exact test of `ties` decides any remaining tie (irrational
//! equal real parts); unequal real parts then separate by refinement.

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::edges::segment_parts;
use super::gaussian::Gaussian;
use super::{ComplexBox, RealInterval};
use crate::{IntegerPolynomial, PolynomialError};

/// Refinement rounds (two bits each) before the exact tie test.
const TIE_TEST_ROUND: u64 = 8;

/// Refinement rounds (two bits each) before two real roots that did not
/// separate are tested for being the same.
const SAME_REAL_ROOT_ROUND: u64 = 4;

/// Pairs of boxes tried to decide whether two non-real roots are the same.
const SAME_COMPLEX_ROOT_ATTEMPTS: u64 = 8;

/// Where one root lies.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RootLocation {
    Real(RealInterval),
    Complex(ComplexBox),
}

/// The upper half-plane boxes sorted, each preceded by its conjugate.
pub(super) fn order_complex(
    polynomial: &IntegerPolynomial,
    upper: Vec<ComplexBox>,
    run: &Run,
) -> Result<Vec<ComplexBox>, PolynomialError> {
    let mut sorted: Vec<ComplexBox> = Vec::with_capacity(upper.len());
    for mut area in upper {
        // Insertion sort: few roots, and each comparison may refine.
        let mut position = sorted.len();
        while position > 0 {
            let ordering = compare_boxes(
                polynomial,
                &mut sorted[position - 1],
                polynomial,
                &mut area,
                run,
            )?;
            if ordering == Ordering::Less {
                break;
            }
            position -= 1;
        }
        sorted.insert(position, area);
    }
    let mut result = Vec::with_capacity(sorted.len() * 2);
    for area in sorted {
        result.push(area.conjugate());
        result.push(area);
    }
    Ok(result)
}

/// Compares two distinct roots (of `first_polynomial` in `first`, of
/// `second_polynomial` in `second`), both in the upper half-plane or both
/// in the lower, by real part, then imaginary part; refines the boxes as
/// needed.
fn compare_boxes(
    first_polynomial: &IntegerPolynomial,
    first: &mut ComplexBox,
    second_polynomial: &IntegerPolynomial,
    second: &mut ComplexBox,
    run: &Run,
) -> Result<Ordering, PolynomialError> {
    let mut bits = 4;
    let mut rounds = 0;
    let mut known_unequal = false;
    loop {
        run.check()?;
        if first.real_upper <= second.real_lower {
            return Ok(Ordering::Less);
        }
        if second.real_upper <= first.real_lower {
            return Ok(Ordering::Greater);
        }
        if !known_unequal {
            let low = first.real_lower.clone().max(second.real_lower.clone());
            let high = first.real_upper.clone().min(second.real_upper.clone());
            let candidate = simplest_between(&low, &high, run)?;
            let rational_tie = on_line(first_polynomial, first, &candidate, run)?
                && on_line(second_polynomial, second, &candidate, run)?;
            // After a few rounds, the exact test (pair-sum resultants):
            // unequal real parts then always separate under refinement.
            let tie = rational_tie
                || (rounds == TIE_TEST_ROUND
                    && super::ties::equal_real_parts(
                        first_polynomial,
                        first,
                        second_polynomial,
                        second,
                        run,
                    )?);
            if tie {
                return compare_imaginary(first_polynomial, first, second_polynomial, second, run);
            }
            known_unequal = rounds == TIE_TEST_ROUND;
        }
        rounds += 1;
        bits += 2;
        *first = first_polynomial.refine_complex_root(first, bits, run)?;
        *second = second_polynomial.refine_complex_root(second, bits, run)?;
    }
}

/// Whether two isolating boxes of the same polynomial hold the same root:
/// their intersection holds a root exactly then (a root in both is in the
/// intersection; distinct roots are each outside the other's box). The
/// intersection's edges lie on the boxes' root-free edges.
fn same_root(
    polynomial: &IntegerPolynomial,
    first: &ComplexBox,
    second: &ComplexBox,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if first == second {
        return Ok(true);
    }
    let Some(common) = intersection(first, second) else {
        return Ok(false);
    };
    match polynomial.complex_root_count(&common, run)? {
        Some(count) => Ok(count > 0),
        None => Err(PolynomialError::Undecided),
    }
}

/// The open box common to two open boxes, if any.
fn intersection(first: &ComplexBox, second: &ComplexBox) -> Option<ComplexBox> {
    let common = ComplexBox {
        real_lower: first.real_lower.clone().max(second.real_lower.clone()),
        real_upper: first.real_upper.clone().min(second.real_upper.clone()),
        imaginary_lower: first
            .imaginary_lower
            .clone()
            .max(second.imaginary_lower.clone()),
        imaginary_upper: first
            .imaginary_upper
            .clone()
            .min(second.imaginary_upper.clone()),
    };
    (common.real_lower < common.real_upper && common.imaginary_lower < common.imaginary_upper)
        .then_some(common)
}

/// The greatest common divisor of the two polynomials, or `None` when they
/// have no root in common.
fn shared_factor(
    first: &IntegerPolynomial,
    second: &IntegerPolynomial,
    run: &Run,
) -> Result<Option<IntegerPolynomial>, PolynomialError> {
    if first == second {
        return Ok(Some(first.clone()));
    }
    let (common, _, _) = first.gcd(second, run)?;
    Ok((common.degree().unwrap_or(0) > 0).then_some(common))
}

/// Whether two intervals that did not separate hold the same root: exactly
/// then the common divisor has a root in both. The ends of an interval
/// are not roots of its polynomial, so they are none of the divisor.
fn same_real_root(
    first_polynomial: &IntegerPolynomial,
    first: &RealInterval,
    second_polynomial: &IntegerPolynomial,
    second: &RealInterval,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let Some(common) = shared_factor(first_polynomial, second_polynomial, run)? else {
        return Ok(false);
    };
    for exact in [first, second] {
        if exact.is_exact() {
            // The point is inside the other interval.
            return Ok(common.sign_at(&exact.lower, run)? == 0);
        }
    }
    let lower = first.lower.clone().max(second.lower.clone());
    let upper = first.upper.clone().min(second.upper.clone());
    match common.real_root_count(Some(&lower), Some(&upper), run)? {
        Some(count) => Ok(count > 0),
        None => Err(PolynomialError::Undecided),
    }
}

/// Whether two boxes in the upper half-plane hold the same root, as
/// [`same_real_root`]. The boxes are refined when the divisor's roots in
/// their intersection cannot be counted.
fn same_complex_root(
    first_polynomial: &IntegerPolynomial,
    first: &mut ComplexBox,
    second_polynomial: &IntegerPolynomial,
    second: &mut ComplexBox,
    run: &Run,
) -> Result<bool, PolynomialError> {
    if first_polynomial == second_polynomial {
        return same_root(first_polynomial, first, second, run);
    }
    if intersection(first, second).is_none() {
        return Ok(false);
    }
    let Some(common) = shared_factor(first_polynomial, second_polynomial, run)? else {
        return Ok(false);
    };
    let mut bits = 4;
    for _ in 0..SAME_COMPLEX_ROOT_ATTEMPTS {
        let Some(area) = intersection(first, second) else {
            return Ok(false);
        };
        if let Some(count) = common.complex_root_count(&area, run)? {
            return Ok(count > 0);
        }
        bits += 2;
        *first = first_polynomial.refine_complex_root(first, bits, run)?;
        *second = second_polynomial.refine_complex_root(second, bits, run)?;
    }
    Err(PolynomialError::Undecided)
}

/// Distinct roots with equal real parts: their imaginary parts differ.
fn compare_imaginary(
    first_polynomial: &IntegerPolynomial,
    first: &mut ComplexBox,
    second_polynomial: &IntegerPolynomial,
    second: &mut ComplexBox,
    run: &Run,
) -> Result<Ordering, PolynomialError> {
    let mut bits = 4;
    loop {
        run.check()?;
        if first.imaginary_upper <= second.imaginary_lower {
            return Ok(Ordering::Less);
        }
        if second.imaginary_upper <= first.imaginary_lower {
            return Ok(Ordering::Greater);
        }
        bits += 2;
        *first = first_polynomial.refine_complex_root(first, bits, run)?;
        *second = second_polynomial.refine_complex_root(second, bits, run)?;
    }
}

/// Whether the box's root lies on the line `Re z = real` (which crosses the
/// box): `p(real + i s)` has a root with `s` in the box's imaginary range.
fn on_line(
    polynomial: &IntegerPolynomial,
    area: &ComplexBox,
    real: &Rational,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let start = Gaussian::new(real.clone(), Rational::ZERO);
    let direction = Gaussian::new(Rational::ZERO, Rational::ONE);
    let (real_part, imaginary_part) = segment_parts(polynomial, &start, &direction, run)?;
    let (common, _, _) = real_part.gcd(&imaginary_part, run)?;
    if common.degree().unwrap_or(0) == 0 {
        return Ok(false);
    }
    let count = common.real_root_count(
        Some(&area.imaginary_lower),
        Some(&area.imaginary_upper),
        run,
    )?;
    Ok(count.is_some_and(|count| count > 0))
}

/// The rational with the smallest denominator (then numerator) strictly
/// between `low < high`, by continued fractions.
pub(super) fn simplest_between(
    low: &Rational,
    high: &Rational,
    run: &Run,
) -> Result<Rational, PolynomialError> {
    if low.signum() < 0 && high.signum() > 0 {
        return Ok(Rational::ZERO);
    }
    if high.signum() <= 0 {
        return Ok(simplest_between(&high.negate(), &low.negate(), run)?.negate());
    }
    // 0 <= low < high.
    let (floor, _) = low.numerator().divide_floor(low.denominator(), run)?;
    let next = Rational::from_integer(floor.add(&Integer::ONE));
    if next < *high {
        return Ok(next);
    }
    let base = Rational::from_integer(floor);
    let above = high.subtract(&base, run)?.reciprocal()?;
    let below_gap = low.subtract(&base, run)?;
    if below_gap.is_zero() {
        // (floor, high): floor + 1/m with m the least integer above 1/(high - floor).
        let (whole, _) = above.numerator().divide_floor(above.denominator(), run)?;
        let m = Rational::from_integer(whole.add(&Integer::ONE));
        return Ok(base.add(&m.reciprocal()?, run)?);
    }
    let inner = simplest_between(&above, &below_gap.reciprocal()?, run)?;
    Ok(base.add(&inner.reciprocal()?, run)?)
}

/// Compares two roots in root order: real roots first, ascending; then by
/// real part, the magnitude of the imaginary part, and the sign of the
/// imaginary part. The locations are refined as needed. The result is
/// `Equal` exactly when the roots are the same number, which two different
/// square-free polynomials may share; their greatest common divisor
/// decides it.
pub fn compare_roots(
    first_polynomial: &IntegerPolynomial,
    first: &mut RootLocation,
    second_polynomial: &IntegerPolynomial,
    second: &mut RootLocation,
    run: &Run,
) -> Result<Ordering, PolynomialError> {
    match (first, second) {
        (RootLocation::Real(_), RootLocation::Complex(_)) => Ok(Ordering::Less),
        (RootLocation::Complex(_), RootLocation::Real(_)) => Ok(Ordering::Greater),
        (RootLocation::Real(a), RootLocation::Real(b)) => {
            let mut bits = 4;
            let mut rounds = 0;
            loop {
                run.check()?;
                if a.is_exact() && b.is_exact() {
                    return Ok(a.lower.cmp(&b.lower));
                }
                if a.upper <= b.lower {
                    return Ok(Ordering::Less);
                }
                if b.upper <= a.lower {
                    return Ok(Ordering::Greater);
                }
                // The same root never separates; different ones always do.
                if rounds == SAME_REAL_ROOT_ROUND
                    && same_real_root(first_polynomial, a, second_polynomial, b, run)?
                {
                    return Ok(Ordering::Equal);
                }
                rounds += 1;
                bits += 2;
                *a = first_polynomial.refine_real_root(a, bits, run)?;
                *b = second_polynomial.refine_real_root(b, bits, run)?;
            }
        }
        (RootLocation::Complex(a), RootLocation::Complex(b)) => {
            let a_upper = a.imaginary_lower.signum() >= 0;
            let b_upper = b.imaginary_lower.signum() >= 0;
            // Compare the upper-half-plane representatives, then put the
            // negative imaginary part first.
            let mut a_mirror = if a_upper { a.clone() } else { a.conjugate() };
            let mut b_mirror = if b_upper { b.clone() } else { b.conjugate() };
            let same_pair = same_complex_root(
                first_polynomial,
                &mut a_mirror,
                second_polynomial,
                &mut b_mirror,
                run,
            )?;
            let ordering = if same_pair {
                Ordering::Equal
            } else {
                let ordering = compare_boxes(
                    first_polynomial,
                    &mut a_mirror,
                    second_polynomial,
                    &mut b_mirror,
                    run,
                )?;
                // Keep the refinement: the callers' boxes shrink too.
                *a = if a_upper {
                    a_mirror
                } else {
                    a_mirror.conjugate()
                };
                *b = if b_upper {
                    b_mirror
                } else {
                    b_mirror.conjugate()
                };
                ordering
            };
            Ok(match ordering {
                Ordering::Equal => match (a_upper, b_upper) {
                    (false, true) => Ordering::Less,
                    (true, false) => Ordering::Greater,
                    _ => Ordering::Equal,
                },
                other => other,
            })
        }
    }
}
