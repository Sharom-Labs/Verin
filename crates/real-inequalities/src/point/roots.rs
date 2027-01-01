//! Real roots of a polynomial over a point, and the order of roots of
//! different polynomials.

use std::cmp::Ordering;

use verin_arithmetic::{Integer, Rational};

use super::{AlgebraicCoordinate, Coordinate, Point};
use crate::limits::{Stop, Work};
use crate::polynomial::{self, Polynomial};

impl Point {
    /// The distinct real roots, ascending, of `p` as a polynomial in the
    /// next variable at the coordinates so far. `p` doesn't vanish there
    /// identically (if it does, no root is listed).
    pub(crate) fn real_roots(
        &mut self,
        p: &Polynomial,
        work: &Work<'_>,
    ) -> Result<Vec<Coordinate>, Stop> {
        let variable = self.len();
        let p = self.normalize(p, variable, work)?;
        if polynomial::degree_in(&p, variable) == 0 {
            return Ok(Vec::new());
        }
        if polynomial::to_univariate(&p, variable).is_some() {
            return self.rational_coefficients(&p, variable, work);
        }
        let p = self.square_free(&p, variable, work)?;
        if polynomial::to_univariate(&p, variable).is_some() {
            return self.rational_coefficients(&p, variable, work);
        }
        if polynomial::degree_in(&p, variable) == 1 {
            return Ok(vec![self.linear_root(p, variable, work)?]);
        }
        let sequence = self.sturm_sequence(&p, variable, work)?;
        let bound = self.root_bound(&p, variable, work)?;
        let lower = bound.negate();
        let changes_lower = self.sign_changes(&sequence, variable, &lower, work)?;
        let changes_upper = self.sign_changes(&sequence, variable, &bound, work)?;
        let mut roots = Vec::new();
        self.isolate(
            &sequence,
            variable,
            (lower, changes_lower),
            (bound, changes_upper),
            &mut roots,
            work,
        )?;
        Ok(roots)
    }

    /// Roots of a polynomial with rational coefficients: each gets its
    /// irreducible factor, and is rational when that factor is linear.
    fn rational_coefficients(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Vec<Coordinate>, Stop> {
        let run = work.run();
        let Some(dense) = polynomial::to_univariate(p, variable) else {
            return Ok(Vec::new());
        };
        let square_free = dense.square_free_part(run)?;
        let intervals = square_free.isolate_real_roots(run)?;
        if intervals.is_empty() {
            return Ok(Vec::new());
        }
        let factors = square_free.factor(run)?.factors;
        let mut roots = Vec::with_capacity(intervals.len());
        for interval in intervals {
            if interval.is_exact() {
                roots.push(Coordinate::Rational(interval.lower));
                continue;
            }
            // Exactly one factor has the one root, hence changes sign.
            let mut owner = &square_free;
            for (factor, _) in &factors {
                if factor.sign_at(&interval.lower, run)? != factor.sign_at(&interval.upper, run)? {
                    owner = factor;
                    break;
                }
            }
            if let [constant, leading] = owner.coefficients() {
                roots.push(Coordinate::Rational(Rational::new(
                    constant.negate(),
                    leading.clone(),
                    run,
                )?));
                continue;
            }
            roots.push(Coordinate::Algebraic(AlgebraicCoordinate {
                polynomial: polynomial::from_univariate(owner, self.variable_count, variable)?,
                lower: interval.lower,
                upper: interval.upper,
            }));
        }
        Ok(roots)
    }

    /// The root of `a x + b`, with an interval strictly around it.
    fn linear_root(
        &mut self,
        p: Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Coordinate, Stop> {
        let bound = self.root_bound(&p, variable, work)?;
        Ok(Coordinate::Algebraic(AlgebraicCoordinate {
            polynomial: p,
            lower: bound.negate(),
            upper: bound,
        }))
    }

    /// A power of two above the absolute value of every root (Cauchy's bound
    /// `1 + max |a_i| / |a_n|`).
    fn root_bound(
        &mut self,
        p: &Polynomial,
        variable: usize,
        work: &Work<'_>,
    ) -> Result<Rational, Stop> {
        let run = work.run();
        let mut coefficients = polynomial::coefficients_in(p, variable)?;
        let Some(leading) = coefficients.pop() else {
            return Ok(Rational::ONE);
        };
        let smallest = loop {
            work.reduction()?;
            let range = self.enclose(&leading, work)?;
            if range.sign().is_some_and(|sign| sign != 0) {
                break range.lower.abs().min(range.upper.abs());
            }
            for index in polynomial::used_variables(&leading) {
                self.halve(index, 4, work)?;
            }
        };
        let mut largest = Rational::ZERO;
        for coefficient in &coefficients {
            largest = largest.max(self.enclose(coefficient, work)?.magnitude());
        }
        let ratio = largest.divide(&smallest, run)?.add(&Rational::ONE, run)?;
        let bits = ratio
            .numerator()
            .bit_length()
            .saturating_sub(ratio.denominator().bit_length())
            .saturating_add(1);
        Ok(Rational::from_integer(Integer::ONE.shift_left(bits)))
    }

    /// How many roots a square-free polynomial has between two rational values
    /// that are not roots.
    pub(crate) fn count_roots(
        &mut self,
        p: &Polynomial,
        variable: usize,
        lower: &Rational,
        upper: &Rational,
        work: &Work<'_>,
    ) -> Result<usize, Stop> {
        let sequence = self.sturm_sequence(p, variable, work)?;
        let below = self.sign_changes(&sequence, variable, lower, work)?;
        let above = self.sign_changes(&sequence, variable, upper, work)?;
        Ok(below.saturating_sub(above))
    }

    /// Sign changes of the sequence at a rational value of `variable`.
    fn sign_changes(
        &mut self,
        sequence: &[Polynomial],
        variable: usize,
        value: &Rational,
        work: &Work<'_>,
    ) -> Result<usize, Stop> {
        let mut changes = 0;
        let mut last = 0;
        for p in sequence {
            let sign = self.sign_over(p, variable, value, work)?;
            if sign != 0 {
                if last == -sign {
                    changes += 1;
                }
                last = sign;
            }
        }
        Ok(changes)
    }

    /// Bisection by Sturm's theorem. The ends are not roots; each comes with
    /// its number of sign changes. Roots are appended in ascending order.
    fn isolate(
        &mut self,
        sequence: &[Polynomial],
        variable: usize,
        lower: (Rational, usize),
        upper: (Rational, usize),
        roots: &mut Vec<Coordinate>,
        work: &Work<'_>,
    ) -> Result<(), Stop> {
        let run = work.run();
        let half = Rational::new(Integer::ONE, Integer::from_i64(2), run)?;
        let mut pending = vec![(lower, upper)];
        while let Some((lower, upper)) = pending.pop() {
            work.reduction()?;
            if lower.0 == upper.0 {
                // A marker for a rational root found between two pieces.
                roots.push(Coordinate::Rational(lower.0));
                continue;
            }
            match lower.1.saturating_sub(upper.1) {
                0 => continue,
                1 => {
                    roots.push(Coordinate::Algebraic(AlgebraicCoordinate {
                        polynomial: sequence[0].clone(),
                        lower: lower.0,
                        upper: upper.0,
                    }));
                    continue;
                }
                _ => {}
            }
            let middle = lower.0.add(&upper.0, run)?.multiply(&half, run)?;
            if self.sign_over(&sequence[0], variable, &middle, work)? != 0 {
                let changes = self.sign_changes(sequence, variable, &middle, work)?;
                pending.push(((middle.clone(), changes), upper));
                pending.push((lower, (middle, changes)));
                continue;
            }
            // The middle is a root: leave a piece around it that has no other.
            let mut radius = middle.subtract(&lower.0, run)?.multiply(&half, run)?;
            loop {
                work.reduction()?;
                let left = middle.subtract(&radius, run)?;
                let right = middle.add(&radius, run)?;
                if self.sign_over(&sequence[0], variable, &left, work)? != 0
                    && self.sign_over(&sequence[0], variable, &right, work)? != 0
                {
                    let changes_left = self.sign_changes(sequence, variable, &left, work)?;
                    let changes_right = self.sign_changes(sequence, variable, &right, work)?;
                    if changes_left.saturating_sub(changes_right) == 1 {
                        pending.push(((right, changes_right), upper));
                        pending.push(((middle.clone(), 0), (middle, 0)));
                        pending.push((lower, (left, changes_left)));
                        break;
                    }
                }
                radius = radius.multiply(&half, run)?;
            }
        }
        Ok(())
    }

    /// The order of two roots over the coordinates so far. Both intervals are
    /// narrowed until they don't meet, unless the roots are equal.
    pub(crate) fn compare(
        &mut self,
        left: &mut Coordinate,
        right: &mut Coordinate,
        work: &Work<'_>,
    ) -> Result<Ordering, Stop> {
        let mut distinct = false;
        let mut round: u32 = 0;
        loop {
            work.run().check()?;
            if let Some(ordering) = apart(left, right) {
                return Ok(ordering);
            }
            if !distinct && round >= 2 {
                if self.equal_roots(left, right, work)? {
                    return Ok(Ordering::Equal);
                }
                distinct = true;
            }
            round += 1;
            if distinct {
                work.reduction()?;
            }
            self.narrow(left, 1 << round.min(6), work)?;
            self.narrow(right, 1 << round.min(6), work)?;
        }
    }

    fn narrow(&mut self, value: &mut Coordinate, bits: u32, work: &Work<'_>) -> Result<(), Stop> {
        if let Coordinate::Algebraic(found) = value {
            *value = self.refine(found.clone(), self.len(), bits, work)?;
        }
        Ok(())
    }

    /// Whether two roots whose intervals meet are the same number.
    fn equal_roots(
        &mut self,
        left: &mut Coordinate,
        right: &mut Coordinate,
        work: &Work<'_>,
    ) -> Result<bool, Stop> {
        let variable = self.len();
        let (first, second) = match (&*left, &*right) {
            (Coordinate::Rational(a), Coordinate::Rational(b)) => return Ok(a == b),
            (Coordinate::Rational(value), Coordinate::Algebraic(root))
            | (Coordinate::Algebraic(root), Coordinate::Rational(value)) => {
                let (value, root) = (value.clone(), root.clone());
                return Ok(root.lower < value
                    && value < root.upper
                    && self.sign_over(&root.polynomial, variable, &value, work)? == 0);
            }
            (Coordinate::Algebraic(a), Coordinate::Algebraic(b)) => (a.clone(), b.clone()),
        };
        if first.polynomial != second.polynomial {
            let common =
                self.common_divisor(&first.polynomial, &second.polynomial, variable, work)?;
            if polynomial::degree_in(&common, variable) == 0 {
                return Ok(false);
            }
            let low = self.sign_over(&common, variable, &first.lower, work)?;
            let high = self.sign_over(&common, variable, &first.upper, work)?;
            if low == high {
                return Ok(false);
            }
        }
        // The first root is a root of the second polynomial, which has one
        // root in the second interval. They are equal exactly when the first
        // root lies there; the ends are not roots, so narrowing tells.
        loop {
            work.reduction()?;
            let (low, high) = left.bounds();
            if second.lower <= *low && *high <= second.upper {
                return Ok(true);
            }
            if *high <= second.lower || second.upper <= *low {
                return Ok(false);
            }
            self.narrow(left, 2, work)?;
            if let Coordinate::Rational(value) = &*left {
                return Ok(second.lower < *value && *value < second.upper);
            }
        }
    }
}

/// The order of two values whose intervals are apart. Algebraic values lie
/// strictly inside their intervals, so two of them may share an end; a
/// rational value must leave a gap for a sample point.
fn apart(left: &Coordinate, right: &Coordinate) -> Option<Ordering> {
    let ((a, b), (c, d)) = (left.bounds(), right.bounds());
    if left.is_rational() && right.is_rational() {
        return Some(a.cmp(c));
    }
    let shared_end = !left.is_rational() && !right.is_rational();
    if b < c || (shared_end && b == c) {
        return Some(Ordering::Less);
    }
    if d < a || (shared_end && d == a) {
        return Some(Ordering::Greater);
    }
    None
}
