//! The exact test for equal real parts of two non-real roots.
//!
//! For a root `α` of `p`, `2 Re α = α + ᾱ` is a real root of the pair-sum
//! polynomial `S(y) = Res_x(p(x), p(y - x))`, whose roots are all sums
//! `α_i + α_j`. With `H₁`, `H₂` the square-free pair-sum polynomials of the
//! two roots' polynomials and `G = gcd(H₁, H₂)`, `Re α = Re β` holds exactly
//! when `2 Re α` and `2 Re β` are the same root of `G`. Each doubled real
//! part is located among its `H`'s isolated real roots by refining the
//! root's box until the doubled real range meets exactly one isolating
//! interval (it lies in one, since it is a root); then Sturm counts of `G`
//! decide membership and sameness.

use cedar_arithmetic::{Integer, Rational};
use cedar_execution::Run;

use super::{ComplexBox, RealInterval};
use crate::{
    IntegerPolynomial, Monomial, MonomialOrder, MultivariateIntegerPolynomial, PolynomialError,
};

/// Refinement rounds while locating a doubled real part.
const LOCATE_ROUNDS: u64 = 200;

/// The square-free part of `Res_x(p(x), p(y - x))`, in `y`.
pub(super) fn pair_sums(
    polynomial: &IntegerPolynomial,
    run: &Run,
) -> Result<IntegerPolynomial, PolynomialError> {
    let order = MonomialOrder::Lexicographic;
    let term = |x: u32, y: u32, value: Integer| (Monomial::from_slice(&[x, y]), value);
    let mut original = Vec::new();
    for (power, coefficient) in polynomial.coefficients().iter().enumerate() {
        if !coefficient.is_zero() {
            original.push(term(power as u32, 0, coefficient.clone()));
        }
    }
    let original = MultivariateIntegerPolynomial::new(2, order, original)?;
    // p(y - x) by Horner's rule.
    let difference = MultivariateIntegerPolynomial::new(
        2,
        order,
        vec![term(0, 1, Integer::ONE), term(1, 0, Integer::from_i64(-1))],
    )?;
    let mut shifted = MultivariateIntegerPolynomial::zero(2, order);
    for coefficient in polynomial.coefficients().iter().rev() {
        run.check()?;
        let constant =
            MultivariateIntegerPolynomial::new(2, order, vec![term(0, 0, coefficient.clone())])?;
        shifted = shifted.multiply(&difference, run)?.add(&constant)?;
    }
    let resultant = original.resultant(&shifted, 0, run)?;
    let mut coefficients: Vec<Integer> = Vec::new();
    for (monomial, value) in resultant.terms() {
        let power = monomial.exponents()[1] as usize;
        if coefficients.len() <= power {
            coefficients.resize(power + 1, Integer::ZERO);
        }
        coefficients[power] = coefficients[power].add(value);
    }
    IntegerPolynomial::new(coefficients).square_free_part(run)
}

/// Whether the roots of `first` in `first_box` and of `second` in
/// `second_box` (non-real, upper half-plane) have equal real parts.
pub(super) fn equal_real_parts(
    first: &IntegerPolynomial,
    first_box: &ComplexBox,
    second: &IntegerPolynomial,
    second_box: &ComplexBox,
    run: &Run,
) -> Result<bool, PolynomialError> {
    let first_sums = pair_sums(first, run)?;
    let second_sums = if first == second {
        first_sums.clone()
    } else {
        pair_sums(second, run)?
    };
    let (common, _, _) = first_sums.gcd(&second_sums, run)?;
    if common.degree().unwrap_or(0) == 0 {
        return Ok(false);
    }
    let first_interval = locate(first, first_box, &first_sums, run)?;
    let second_interval = locate(second, second_box, &second_sums, run)?;
    if !holds_root(&common, &first_interval, run)? || !holds_root(&common, &second_interval, run)? {
        return Ok(false);
    }
    if first_interval == second_interval {
        return Ok(true);
    }
    // Each interval holds exactly one root of `common`; one exact point
    // inside the other interval, or one root in their hull, means one root.
    match (first_interval.is_exact(), second_interval.is_exact()) {
        (true, true) => Ok(false),
        (true, false) => Ok(inside(&first_interval.lower, &second_interval)),
        (false, true) => Ok(inside(&second_interval.lower, &first_interval)),
        (false, false) => {
            if first_interval.upper <= second_interval.lower
                || second_interval.upper <= first_interval.lower
            {
                return Ok(false);
            }
            let lower = first_interval
                .lower
                .clone()
                .min(second_interval.lower.clone());
            let upper = first_interval
                .upper
                .clone()
                .max(second_interval.upper.clone());
            Ok(common.real_root_count(Some(&lower), Some(&upper), run)? == Some(1))
        }
    }
}

fn inside(point: &Rational, interval: &RealInterval) -> bool {
    interval.lower < *point && *point < interval.upper
}

/// Whether the interval (isolating one root of a multiple of `common`)
/// holds a root of `common`.
fn holds_root(
    common: &IntegerPolynomial,
    interval: &RealInterval,
    run: &Run,
) -> Result<bool, PolynomialError> {
    Ok(if interval.is_exact() {
        common.sign_at(&interval.lower, run)? == 0
    } else {
        common.real_root_count(Some(&interval.lower), Some(&interval.upper), run)? == Some(1)
    })
}

/// The isolating interval of `sums` holding `2 Re α` for the root `α` of
/// `polynomial` in `area`.
fn locate(
    polynomial: &IntegerPolynomial,
    area: &ComplexBox,
    sums: &IntegerPolynomial,
    run: &Run,
) -> Result<RealInterval, PolynomialError> {
    let intervals = sums.isolate_real_roots(run)?;
    let two = Rational::from_integer(Integer::from_i64(2));
    let mut current = area.clone();
    let mut bits = 4;
    for _ in 0..LOCATE_ROUNDS {
        run.check()?;
        let low = current.real_lower.multiply(&two, run)?;
        let high = current.real_upper.multiply(&two, run)?;
        let mut meeting = intervals.iter().filter(|interval| {
            if interval.is_exact() {
                low <= interval.lower && interval.lower <= high
            } else {
                interval.lower < high && low < interval.upper
            }
        });
        if let (Some(found), None) = (meeting.next(), meeting.next()) {
            return Ok(found.clone());
        }
        bits += 2;
        current = polynomial.refine_complex_root(&current, bits, run)?;
    }
    Err(PolynomialError::Undecided)
}
