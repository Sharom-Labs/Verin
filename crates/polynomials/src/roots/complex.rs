//! Non-real roots: counting in rectangles by the argument principle and
//! isolating by quadtree search.
//!
//! On an edge traversed from `t = 0` to `t = 1` with `p = R + i I`, the
//! Cauchy index of `R / I` is `V(0) - V(1)` for the Sturm sequence of
//! `(I, R)`, provided `I` is nonzero at the corners and `R`, `I` have no
//! common zero on the edge (no root of `p` on it). The index counts each
//! upward crossing of the argument through a multiple of `π`, so the four
//! indices of a counterclockwise boundary add up to twice the number of
//! roots inside.

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use super::edges::segment_parts;
use super::gaussian::Gaussian;
use super::sturm::{End, sturm_chain, variations_at};
use super::{ComplexBox, RootIsolation};
use crate::{IntegerPolynomial, PolynomialError};

/// How many perturbed split points to try before giving up on a split.
const SPLIT_ATTEMPTS: i64 = 24;

impl IntegerPolynomial {
    /// The number of roots (with multiplicity) inside the open box, or
    /// `None` when the box cannot be decided as given: a root on its
    /// boundary, or the imaginary part of the polynomial vanishing at a
    /// corner (move the box slightly).
    pub fn complex_root_count(
        &self,
        area: &ComplexBox,
        run: &Run,
    ) -> Result<Option<usize>, PolynomialError> {
        let corners = [
            Gaussian::new(area.real_lower.clone(), area.imaginary_lower.clone()),
            Gaussian::new(area.real_upper.clone(), area.imaginary_lower.clone()),
            Gaussian::new(area.real_upper.clone(), area.imaginary_upper.clone()),
            Gaussian::new(area.real_lower.clone(), area.imaginary_upper.clone()),
        ];
        let mut total: i64 = 0;
        for index in 0..4 {
            let start = &corners[index];
            let end = &corners[(index + 1) % 4];
            let direction = Gaussian::new(
                end.real.subtract(&start.real, run)?,
                end.imaginary.subtract(&start.imaginary, run)?,
            );
            match edge_index(self, start, &direction, run)? {
                Some(value) => total += value,
                None => return Ok(None),
            }
        }
        if total < 0 || total % 2 != 0 {
            return Err(PolynomialError::Undecided);
        }
        Ok(Some((total / 2) as usize))
    }

    /// Every root of a square-free polynomial, isolated, in root order.
    /// Empty for a constant, zero included.
    pub fn isolate_roots(&self, run: &Run) -> Result<RootIsolation, PolynomialError> {
        let degree = self.degree().unwrap_or(0);
        if degree == 0 {
            return Ok(RootIsolation {
                real: Vec::new(),
                complex: Vec::new(),
            });
        }
        let real = self.isolate_real_roots(run)?;
        let count = (degree - real.len()) / 2;
        let upper = match super::inclusion::upper_half_plane(self, real.len(), count, run)? {
            Some(found) => found,
            None => upper_half_plane_roots(self, count, run)?,
        };
        let complex = super::order::order_complex(self, upper, run)?;
        Ok(RootIsolation { real, complex })
    }

    /// The box narrowed until both sides are at most `2^-bits` wide, still
    /// isolating its root: by Newton's method checked with one count, else
    /// by bisection (the longer side first; one count per step: the split
    /// line is free of roots once the first half is decided, so the other
    /// half holds the root when the first does not).
    pub fn refine_complex_root(
        &self,
        area: &ComplexBox,
        bits: u64,
        run: &Run,
    ) -> Result<ComplexBox, PolynomialError> {
        let limit = Rational::new(Integer::ONE, Integer::ONE.shift_left(bits), run)?;
        let mut current = area.clone();
        // Newton first (quadratic), checked by one count; after each
        // failure a few bisection steps bring the start closer.
        let mut until_newton = 0;
        loop {
            run.check()?;
            let width = current.real_upper.subtract(&current.real_lower, run)?;
            let height = current
                .imaginary_upper
                .subtract(&current.imaginary_lower, run)?;
            if width <= limit && height <= limit {
                return Ok(current);
            }
            if until_newton == 0 {
                if let Some(found) = super::newton::refine_complex(self, &current, bits, run)? {
                    return Ok(found);
                }
                until_newton = 4;
            }
            until_newton -= 1;
            current = halve(self, &current, width >= height, run)?;
        }
    }
}

/// The half of an isolating box that holds its root.
fn halve(
    polynomial: &IntegerPolynomial,
    area: &ComplexBox,
    along_real: bool,
    run: &Run,
) -> Result<ComplexBox, PolynomialError> {
    let [(first, count), (second, _)] = bisect(polynomial, area, along_real, 1, run)?;
    Ok(if count == 1 { first } else { second })
}

/// The two halves of a box holding `inside` roots, split across the real
/// side (`along_real`) or the imaginary side near the middle (moved
/// slightly while the split line is degenerate), with their counts. Only
/// the first half is counted: once it is decided the split line holds no
/// root, so the second holds the rest.
fn bisect(
    polynomial: &IntegerPolynomial,
    area: &ComplexBox,
    along_real: bool,
    inside: usize,
    run: &Run,
) -> Result<[(ComplexBox, usize); 2], PolynomialError> {
    let (lower, upper) = if along_real {
        (&area.real_lower, &area.real_upper)
    } else {
        (&area.imaginary_lower, &area.imaginary_upper)
    };
    let middle = half(lower, upper, run)?;
    let side = upper.subtract(lower, run)?;
    for attempt in 0..SPLIT_ATTEMPTS {
        run.check()?;
        let step = if attempt % 2 == 1 {
            (attempt + 1) / 2
        } else {
            -(attempt / 2)
        };
        let fraction = Rational::new(Integer::from_i64(step), Integer::from_i64(64), run)?;
        let split = middle.add(&side.multiply(&fraction, run)?, run)?;
        let mut first = area.clone();
        let mut second = area.clone();
        if along_real {
            first.real_upper = split.clone();
            second.real_lower = split;
        } else {
            first.imaginary_upper = split.clone();
            second.imaginary_lower = split;
        }
        match polynomial.complex_root_count(&first, run)? {
            Some(count) if count <= inside => {
                return Ok([(first, count), (second, inside - count)]);
            }
            Some(_) => return Err(PolynomialError::Undecided),
            None => continue,
        }
    }
    Err(PolynomialError::Undecided)
}

/// The Cauchy index of `R / I` along one edge, or `None` (degenerate).
fn edge_index(
    polynomial: &IntegerPolynomial,
    start: &Gaussian,
    direction: &Gaussian,
    run: &Run,
) -> Result<Option<i64>, PolynomialError> {
    let (real, imaginary) = segment_parts(polynomial, start, direction, run)?;
    let zero = Rational::ZERO;
    let one = Rational::ONE;
    if imaginary.sign_at(&zero, run)? == 0 || imaginary.sign_at(&one, run)? == 0 {
        return Ok(None);
    }
    let chain = sturm_chain(&imaginary, &real, run)?;
    // The last element is gcd(I, R): a zero of it on [0, 1] is a root of p
    // on the edge (the corners are excluded: I is nonzero there).
    if let Some(gcd) = chain.last()
        && gcd.degree().unwrap_or(0) > 0
        && gcd.real_root_count(Some(&zero), Some(&one), run)? != Some(0)
    {
        return Ok(None);
    }
    let start_variations = variations_at(&chain, End::Point(&zero), run)? as i64;
    let end_variations = variations_at(&chain, End::Point(&one), run)? as i64;
    Ok(Some(start_variations - end_variations))
}

fn half(a: &Rational, b: &Rational, run: &Run) -> Result<Rational, PolynomialError> {
    let two = Rational::from_integer(Integer::from_i64(2));
    Ok(a.add(b, run)?.divide(&two, run)?)
}

/// Isolating boxes of the `count` roots in the open upper half-plane, in
/// no particular order.
fn upper_half_plane_roots(
    polynomial: &IntegerPolynomial,
    count: usize,
    run: &Run,
) -> Result<Vec<ComplexBox>, PolynomialError> {
    if count == 0 {
        return Ok(Vec::new());
    }
    let bits = super::descartes::root_bound_bits(polynomial.coefficients());
    let bound = Rational::from_integer(Integer::ONE.shift_left(bits));
    let mut bottom = Rational::new(Integer::ONE, Integer::from_i64(8), run)?;
    let nudge = Rational::new(Integer::from_i64(65), Integer::from_i64(64), run)?;
    let mut right = bound.clone();
    let two = Rational::from_integer(Integer::from_i64(2));
    let four = Rational::from_integer(Integer::from_i64(4));
    let mut attempts = 0;
    let start = loop {
        run.check()?;
        // Unequal sides, so symmetric polynomials (zero imaginary part on
        // the diagonals or the imaginary axis) rarely put a corner on a
        // degenerate line.
        let area = ComplexBox {
            real_lower: right.add(&right.divide(&four, run)?, run)?.negate(),
            real_upper: right.clone(),
            imaginary_lower: bottom.clone(),
            imaginary_upper: right.add(&right.divide(&two, run)?, run)?,
        };
        match polynomial.complex_root_count(&area, run)? {
            Some(found) if found == count => break area,
            Some(_) => {
                bottom = half(&bottom, &Rational::ZERO, run)?;
                attempts = 0;
            }
            None => {
                attempts += 1;
                if attempts > SPLIT_ATTEMPTS {
                    return Err(PolynomialError::Undecided);
                }
                bottom = bottom.multiply(&nudge, run)?;
                right = right.multiply(&nudge, run)?;
            }
        }
    };
    let mut found = Vec::with_capacity(count);
    let mut pending = vec![(start, count)];
    while let Some((area, inside)) = pending.pop() {
        run.check()?;
        if inside == 1 {
            found.push(area);
            continue;
        }
        let width = area.real_upper.subtract(&area.real_lower, run)?;
        let height = area.imaginary_upper.subtract(&area.imaginary_lower, run)?;
        for (child, count) in bisect(polynomial, &area, width >= height, inside, run)? {
            if count > 0 {
                pending.push((child, count));
            }
        }
    }
    Ok(found)
}
