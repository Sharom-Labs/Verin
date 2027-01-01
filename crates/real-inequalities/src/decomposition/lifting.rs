//! Visiting the cells of a decomposition.

use std::cmp::Ordering;

use super::{Projection, Quantifier};
use crate::formula::Formula;
use crate::limits::{Stop, Work};
use crate::point::{Coordinate, Point, gap};
use crate::polynomial::{self, Polynomial};

/// One cell of the space of the free variables.
#[derive(Clone, Debug)]
pub(crate) struct FreeCell {
    /// The signs of all factors with a free last variable, level by level.
    pub(crate) signs: Vec<Vec<i32>>,
    /// For each level: whether the cell is a section there, and its place
    /// from below.
    pub(crate) places: Vec<Place>,
    pub(crate) holds: bool,
}

/// Where a cell lies in its stack.
#[derive(Clone, Debug)]
pub(crate) enum Place {
    /// On a root.
    Section(Coordinate),
    /// Strictly between neighboring roots; `None` is an infinite end.
    Sector(Option<Coordinate>, Option<Coordinate>),
}

/// A root in a stack with the factors that vanish there.
pub(super) struct StackRoot {
    value: Coordinate,
    factors: Vec<usize>,
}

/// The state of a depth-first visit.
pub(crate) struct Decomposition<'a> {
    pub(crate) projection: &'a Projection,
    pub(crate) formula: &'a Formula,
    /// How many variables at the front are free.
    pub(crate) free: usize,
    /// One for each later variable.
    pub(crate) quantifiers: &'a [Quantifier],
    /// Visit only cells of full dimension.
    pub(crate) open_cells_only: bool,
    /// Stop after the first cell of the free space that holds.
    pub(crate) first_only: bool,
    /// Visit the cells of the free variables from above.
    pub(crate) descending: bool,
    pub(crate) cells: Vec<FreeCell>,
}

impl Decomposition<'_> {
    /// Visits everything. For a formula without free variables the truth is
    /// returned, with a point that shows it: a solution when the outermost
    /// quantifiers are "exists" and the answer is yes, a counterexample when
    /// they are "for all" and it is no.
    pub(crate) fn run(&mut self, work: &Work<'_>) -> Result<(bool, Option<Point>), Stop> {
        let mut point = Point::new(self.projection.variable_count());
        let mut signs = Vec::new();
        let mut places = Vec::new();
        self.visit(&mut point, &mut signs, &mut places, work)
    }

    fn visit(
        &mut self,
        point: &mut Point,
        signs: &mut Vec<Vec<i32>>,
        places: &mut Vec<Place>,
        work: &Work<'_>,
    ) -> Result<(bool, Option<Point>), Stop> {
        work.cell()?;
        let level = point.len();
        if level < self.free {
            return self.visit_free(point, signs, places, work);
        }
        if let Some(truth) = self.projection.truth(self.formula, signs)? {
            return Ok((truth, Some(point.clone())));
        }
        if level == self.projection.variable_count() {
            // Every sign is known here, so the truth was settled above.
            return Err(Stop::Limit(crate::Limit::CertificateRejected));
        }
        let quantifier = self.quantifiers[level - self.free];
        // The value that settles the quantifier.
        let settling = quantifier == Quantifier::Exists;
        let stack = self.stack(point, work)?;
        for wanted_section in [false, true] {
            if wanted_section && self.open_cells_only {
                break;
            }
            for (place, list) in stack.cells(work)? {
                if matches!(place, CellPlace::Section(_)) != wanted_section {
                    continue;
                }
                let sample = stack.sample(&place, work)?;
                point.push(sample);
                let list = self.complete_signs(point, level, list, work)?;
                signs.push(list);
                let found = self.visit(point, signs, places, work);
                signs.pop();
                point.pop();
                let (truth, shown) = found?;
                if truth == settling {
                    // The point has the coordinates of this block of equal
                    // quantifiers, and no later ones.
                    return Ok((truth, shown));
                }
            }
        }
        Ok((!settling, Some(point.clone())))
    }

    fn visit_free(
        &mut self,
        point: &mut Point,
        signs: &mut Vec<Vec<i32>>,
        places: &mut Vec<Place>,
        work: &Work<'_>,
    ) -> Result<(bool, Option<Point>), Stop> {
        let level = point.len();
        let stack = self.stack(point, work)?;
        let mut shown = None;
        let mut cells = stack.cells(work)?;
        if self.descending {
            cells.reverse();
        }
        for (place, list) in cells {
            let sample = stack.sample(&place, work)?;
            point.push(sample);
            let list = self.complete_signs(point, level, list, work)?;
            signs.push(list);
            places.push(stack.place(&place));
            let found = self.visit(point, signs, places, work);
            if let Ok((truth, at)) = &found {
                if level + 1 == self.free {
                    self.cells.push(FreeCell {
                        signs: signs.clone(),
                        places: places.clone(),
                        holds: *truth,
                    });
                }
                if *truth && shown.is_none() {
                    shown = Some(at.clone());
                }
            }
            places.pop();
            signs.pop();
            point.pop();
            let (truth, _) = found?;
            if truth && self.first_only {
                break;
            }
        }
        match shown {
            Some(at) => Ok((true, at)),
            None => Ok((false, None)),
        }
    }

    /// The roots over `point` of the factors of the next level.
    fn stack(&self, point: &mut Point, work: &Work<'_>) -> Result<Stack, Stop> {
        let level = point.len();
        let mut stack = Stack::new(self.projection.levels[level].len());
        for (index, factor) in self.projection.levels[level].iter().enumerate() {
            let (residual, vanishes) = point.lazard_residual(factor, work)?;
            if vanishes {
                stack.vanishing.push(index);
            }
            for root in point.real_roots(&residual, work)? {
                stack.insert(point, root, index, work)?;
            }
        }
        Ok(stack)
    }

    /// The signs of the factors of `level` at the point. `vanishing` says which
    /// are zero there; the stack knows, so no exact test for zero is needed.
    fn complete_signs(
        &self,
        point: &mut Point,
        level: usize,
        vanishing: Vec<bool>,
        work: &Work<'_>,
    ) -> Result<Vec<i32>, Stop> {
        let mut signs = Vec::with_capacity(vanishing.len());
        for (factor, zero) in self.projection.levels[level].iter().zip(vanishing) {
            signs.push(if zero {
                0
            } else {
                point.sign_of_nonzero(factor, work)?
            });
        }
        Ok(signs)
    }
}

/// The sorted roots over one sample point.
pub(super) struct Stack {
    roots: Vec<StackRoot>,
    /// Factors that vanish on the whole line.
    vanishing: Vec<usize>,
    count: usize,
}

/// A cell of a stack by position.
pub(super) enum CellPlace {
    Section(usize),
    /// The sector below the root with this index (the last is above all).
    Sector(usize),
}

impl Stack {
    /// No roots yet, of `count` factors.
    pub(super) fn new(count: usize) -> Stack {
        Stack {
            roots: Vec::new(),
            vanishing: Vec::new(),
            count,
        }
    }

    /// Puts a root in order; equal roots become one.
    pub(super) fn insert(
        &mut self,
        point: &mut Point,
        root: Coordinate,
        factor: usize,
        work: &Work<'_>,
    ) -> Result<(), Stop> {
        let mut root = root;
        let (mut low, mut high) = (0, self.roots.len());
        while low < high {
            let middle = (low + high) / 2;
            match point.compare(&mut self.roots[middle].value, &mut root, work)? {
                Ordering::Less => low = middle + 1,
                Ordering::Greater => high = middle,
                Ordering::Equal => {
                    // Keep the simpler description.
                    let old = &mut self.roots[middle];
                    if root.is_rational() {
                        old.value = root;
                    }
                    old.factors.push(factor);
                    return Ok(());
                }
            }
        }
        self.roots.insert(
            low,
            StackRoot {
                value: root,
                factors: vec![factor],
            },
        );
        Ok(())
    }

    /// The cells from below, each with the factors that vanish there.
    pub(super) fn cells(&self, work: &Work<'_>) -> Result<Vec<(CellPlace, Vec<bool>)>, Stop> {
        work.run().check()?;
        let mut on_line = vec![false; self.count];
        for &factor in &self.vanishing {
            on_line[factor] = true;
        }
        let mut cells = Vec::with_capacity(2 * self.roots.len() + 1);
        for (index, root) in self.roots.iter().enumerate() {
            cells.push((CellPlace::Sector(index), on_line.clone()));
            let mut zero = on_line.clone();
            for &factor in &root.factors {
                zero[factor] = true;
            }
            cells.push((CellPlace::Section(index), zero));
        }
        cells.push((CellPlace::Sector(self.roots.len()), on_line));
        Ok(cells)
    }

    /// A point of the cell, rational in a sector. Neighboring intervals were
    /// separated when the roots were put in order.
    pub(super) fn sample(&self, place: &CellPlace, work: &Work<'_>) -> Result<Coordinate, Stop> {
        let index = match place {
            CellPlace::Section(index) => return Ok(self.roots[*index].value.clone()),
            CellPlace::Sector(index) => *index,
        };
        let lower = index.checked_sub(1).map(|i| &self.roots[i].value);
        let upper = self.roots.get(index).map(|root| &root.value);
        Ok(Coordinate::Rational(gap(lower, upper, work.run())?))
    }

    fn place(&self, place: &CellPlace) -> Place {
        match place {
            CellPlace::Section(index) => Place::Section(self.roots[*index].value.clone()),
            CellPlace::Sector(index) => Place::Sector(
                index.checked_sub(1).map(|i| self.roots[i].value.clone()),
                self.roots.get(*index).map(|root| root.value.clone()),
            ),
        }
    }
}

impl Point {
    /// Lazard's evaluation of `p`, a polynomial in the variables up to the
    /// next one: before each coordinate `α_i` is put in, the power of
    /// `x_i - α_i` that divides the polynomial is removed. Up to a positive
    /// factor this is the first derivative in `x_i` that doesn't vanish there.
    /// Also whether `p` itself vanishes on the whole line.
    pub(crate) fn lazard_residual(
        &mut self,
        p: &Polynomial,
        work: &Work<'_>,
    ) -> Result<(Polynomial, bool), Stop> {
        let run = work.run();
        let mut result = p.clone();
        let mut vanishes = false;
        for index in 0..self.len() {
            while self.vanishes_from(&result, index, work)? {
                vanishes = true;
                result = polynomial::primitive(&result.derivative(index, run)?, run)?;
            }
            if let Coordinate::Rational(value) = &self.coordinates()[index] {
                result = polynomial::substitute_rational(&result, index, value, work)?;
            }
        }
        Ok((result, vanishes))
    }

    /// Whether `p`, a polynomial in the variables up to the next one, vanishes
    /// for every value of the next one.
    pub(crate) fn vanishes_on_line(
        &mut self,
        p: &Polynomial,
        work: &Work<'_>,
    ) -> Result<bool, Stop> {
        match self.len().checked_sub(1) {
            Some(last) => self.vanishes_from(p, last, work),
            None => Ok(p.is_zero()),
        }
    }

    /// Whether `p(α_0, ..., α_index, x_(index+1), ...)` is the zero polynomial.
    fn vanishes_from(
        &mut self,
        p: &Polynomial,
        index: usize,
        work: &Work<'_>,
    ) -> Result<bool, Stop> {
        if p.is_zero() {
            // Excluded by the steps before; stop instead of looping.
            return Ok(false);
        }
        let count = self.variable_count();
        let mut tails: Vec<Vec<u32>> = Vec::new();
        let mut heads: Vec<Vec<(verin_polynomials::Monomial, verin_arithmetic::Integer)>> =
            Vec::new();
        for (monomial, coefficient) in p.terms() {
            let mut head = monomial.exponents().to_vec();
            let tail = head[index + 1..].to_vec();
            for exponent in &mut head[index + 1..] {
                *exponent = 0;
            }
            let term = (verin_polynomials::Monomial::new(head), coefficient.clone());
            match tails.iter().position(|known| *known == tail) {
                Some(place) => heads[place].push(term),
                None => {
                    tails.push(tail);
                    heads.push(vec![term]);
                }
            }
        }
        for terms in heads {
            let coefficient = Polynomial::new(count, polynomial::ORDER, terms)?;
            if self.sign_of(&coefficient, work)? != 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
