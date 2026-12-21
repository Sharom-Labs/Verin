//! Real root isolation by Descartes' rule of signs with bisection, and
//! refinement by bisection on signs.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::RealInterval;
use super::descartes::{
    divide_by_x_minus_one, halve_variable, primitive, reflect, root_bound_bits, scale_variable,
    unit_interval_variations, value_at_one,
};
use crate::{IntegerPolynomial, PolynomialError};

/// A subinterval `(c / 2^d, (c + 1) / 2^d)` of `(0, 1)` in the scaled
/// variable, with `q` its transformed polynomial (its roots in `(0, 1)` are
/// the original's in the subinterval). The flags say whether an endpoint is
/// a root found earlier (divided out of `q`).
struct Piece {
    q: Vec<Integer>,
    numerator: Integer,
    depth: u64,
    lower_is_root: bool,
    upper_is_root: bool,
}

impl IntegerPolynomial {
    /// Isolating intervals of the distinct real roots of a square-free
    /// polynomial, ascending. Each is an exact rational root or an open
    /// interval with dyadic endpoints where the polynomial has opposite
    /// signs.
    pub fn isolate_real_roots(&self, run: &Run) -> Result<Vec<RealInterval>, PolynomialError> {
        let Some(degree) = self.degree() else {
            return Ok(Vec::new());
        };
        if degree == 0 {
            return Ok(Vec::new());
        }
        let mut coefficients = self.coefficients().to_vec();
        let mut zero_root = false;
        if coefficients[0].is_zero() {
            zero_root = true;
            coefficients.remove(0);
        }
        let mut negative = positive_roots(&reflect(&coefficients), zero_root, run)?;
        let positive = positive_roots(&coefficients, zero_root, run)?;
        let mut result = Vec::with_capacity(negative.len() + positive.len() + 1);
        negative.reverse();
        for interval in negative {
            result.push(RealInterval {
                lower: interval.upper.negate(),
                upper: interval.lower.negate(),
            });
        }
        if zero_root {
            result.push(RealInterval {
                lower: Rational::ZERO,
                upper: Rational::ZERO,
            });
        }
        result.extend(positive);
        Ok(result)
    }

    /// The interval narrowed by checked Newton steps or bisection until its width is at most
    /// `2^-bits` (exact roots are returned as they are). The interval must
    /// isolate a root as [`IntegerPolynomial::isolate_real_roots`] gives it.
    pub fn refine_real_root(
        &self,
        interval: &RealInterval,
        bits: u64,
        run: &Run,
    ) -> Result<RealInterval, PolynomialError> {
        let mut lower = interval.lower.clone();
        let mut upper = interval.upper.clone();
        if lower == upper {
            return Ok(interval.clone());
        }
        let lower_sign = self.sign_at(&lower, run)?;
        let width_limit = Rational::new(Integer::ONE, Integer::ONE.shift_left(bits), run)?;
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
        // Newton first (quadratic), checked by a sign change; after each
        // failure a few bisection steps bring the start closer.
        let mut until_newton = 0;
        loop {
            run.check()?;
            let width = upper.subtract(&lower, run)?;
            if width <= width_limit {
                return Ok(RealInterval { lower, upper });
            }
            if until_newton == 0 {
                let current = RealInterval {
                    lower: lower.clone(),
                    upper: upper.clone(),
                };
                if bits >= 512
                    && let Some(found) = super::rounded_real::refine(self, &current, bits, run)?
                {
                    return Ok(found);
                }
                if let Some(found) = super::newton::refine_real(self, &current, bits, run)? {
                    return Ok(found);
                }
                until_newton = 4;
            }
            until_newton -= 1;
            let middle = lower.add(&upper, run)?.multiply(&half, run)?;
            let sign = self.sign_at(&middle, run)?;
            if sign == 0 {
                return Ok(RealInterval {
                    lower: middle.clone(),
                    upper: middle,
                });
            }
            if sign == lower_sign {
                lower = middle;
            } else {
                upper = middle;
            }
        }
    }
}

/// Isolating intervals of the roots in `(0, ∞)` of a square-free
/// polynomial with a nonzero constant term, ascending. `zero_is_root`:
/// zero is a root of the original polynomial, so no interval may end there.
fn positive_roots(
    coefficients: &[Integer],
    zero_is_root: bool,
    run: &Run,
) -> Result<Vec<RealInterval>, PolynomialError> {
    if coefficients.len() <= 1 {
        return Ok(Vec::new());
    }
    let bits = root_bound_bits(coefficients);
    let scaled = primitive(scale_variable(coefficients, bits), run)?;
    let mut found: Vec<(Integer, u64, bool)> = Vec::new();
    let mut stack = vec![Piece {
        q: scaled,
        numerator: Integer::ZERO,
        depth: 0,
        lower_is_root: zero_is_root,
        upper_is_root: false,
    }];
    while let Some(piece) = stack.pop() {
        run.check()?;
        let variations = unit_interval_variations(&piece.q, run)?;
        if variations == 0 {
            continue;
        }
        if variations == 1 && !piece.lower_is_root && !piece.upper_is_root {
            found.push((piece.numerator, piece.depth, false));
            continue;
        }
        let mut left = halve_variable(&piece.q);
        let mut right = super::descartes::shift_by_one(&left, run)?;
        let middle_is_root = right[0].is_zero();
        let doubled = piece.numerator.shift_left(1);
        let depth = piece.depth + 1;
        if middle_is_root {
            found.push((doubled.add(&Integer::ONE), depth, true));
            right.remove(0);
            debug_assert!(value_at_one(&left).is_zero());
            left = divide_by_x_minus_one(&left);
        }
        stack.push(Piece {
            q: primitive(right, run)?,
            numerator: doubled.add(&Integer::ONE),
            depth,
            lower_is_root: middle_is_root,
            upper_is_root: piece.upper_is_root,
        });
        stack.push(Piece {
            q: primitive(left, run)?,
            numerator: doubled,
            depth,
            lower_is_root: piece.lower_is_root,
            upper_is_root: middle_is_root,
        });
    }
    // Back to the original variable: x = 2^bits · (c / 2^d).
    let mut intervals = Vec::with_capacity(found.len());
    for (numerator, depth, exact) in found {
        let lower = dyadic(&numerator, bits, depth, run)?;
        if exact {
            intervals.push(RealInterval {
                lower: lower.clone(),
                upper: lower,
            });
        } else {
            let upper = dyadic(&numerator.add(&Integer::ONE), bits, depth, run)?;
            intervals.push(RealInterval { lower, upper });
        }
    }
    intervals.sort_by(|a, b| a.lower.cmp(&b.lower));
    Ok(intervals)
}

/// `numerator · 2^bits / 2^depth`.
fn dyadic(
    numerator: &Integer,
    bits: u64,
    depth: u64,
    run: &Run,
) -> Result<Rational, PolynomialError> {
    if depth <= bits {
        Ok(Rational::from_integer(numerator.shift_left(bits - depth)))
    } else {
        Ok(Rational::new(
            numerator.clone(),
            Integer::ONE.shift_left(depth - bits),
            run,
        )?)
    }
}
