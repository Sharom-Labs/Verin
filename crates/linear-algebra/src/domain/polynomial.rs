//! Sparse polynomials over the Gaussian integers, in a fixed set of
//! variables with known degree bounds.
//!
//! An exponent vector packs into one key in mixed radix, variable 0 most
//! significant, each variable's radix one more than twice the largest
//! degree any value of the computation can reach. Then the product of two
//! monomials is the sum of their keys (no digit ever carries) and the
//! lexicographic order is the order of the keys. Products and exact
//! quotients accumulate in a dense array indexed by key ([`Arithmetic`]),
//! so no sorting or hashing happens inside the loops; key spaces too large
//! for the array (many variables, such as a matrix of distinct symbols)
//! accumulate in a hash map instead ([`super::sparse`]).

use std::collections::BinaryHeap;

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind};

use super::gaussian::{Division, Gaussian};
use super::sparse::Sparse;
use super::wide::Wide;

/// The largest key space at all (a sum of two keys, the most any
/// operation forms, stays below `2^63`); larger domains use the expression
/// path.
pub(crate) const SPACE_LIMIT: u64 = 1 << 62;

/// The largest key space the dense accumulator serves; larger ones use the
/// hash map.
const DENSE_LIMIT: u64 = 1 << 16;

/// How exponent vectors pack into keys.
#[derive(Clone, Debug)]
pub(crate) struct Layout {
    radices: Vec<u64>,
    strides: Vec<u64>,
    pub(crate) space: u64,
}

impl Layout {
    /// The layout for these radices, or `None` if the key space is larger
    /// than [`SPACE_LIMIT`].
    pub(crate) fn new(radices: Vec<u64>) -> Option<Layout> {
        let mut strides = vec![0; radices.len()];
        let mut space: u64 = 1;
        for index in (0..radices.len()).rev() {
            strides[index] = space;
            space = space.checked_mul(radices[index])?;
            if space > SPACE_LIMIT {
                return None;
            }
        }
        Some(Layout {
            radices,
            strides,
            space,
        })
    }

    /// How many variables the keys pack.
    pub(crate) fn variables(&self) -> usize {
        self.radices.len()
    }

    pub(crate) fn space(&self) -> usize {
        self.space as usize
    }

    /// The key of `exponent` in variable `variable` alone.
    pub(crate) fn power_key(&self, variable: usize, exponent: u64) -> u64 {
        self.strides[variable] * exponent
    }

    /// The exponent of `variable` in `key`.
    pub(crate) fn exponent(&self, key: u64, variable: usize) -> u64 {
        (key / self.strides[variable]) % self.radices[variable]
    }

    /// Whether the monomial `divisor` divides the monomial `key`.
    pub(crate) fn divides(&self, divisor: u64, key: u64) -> bool {
        (0..self.radices.len())
            .all(|variable| self.exponent(divisor, variable) <= self.exponent(key, variable))
    }
}

/// Terms with nonzero coefficients, keys strictly decreasing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Polynomial {
    pub(crate) terms: Vec<(u64, Gaussian)>,
}

impl Polynomial {
    pub(crate) fn zero() -> Polynomial {
        Polynomial { terms: Vec::new() }
    }

    pub(crate) fn constant(value: Gaussian) -> Polynomial {
        if value.is_zero() {
            return Polynomial::zero();
        }
        Polynomial {
            terms: vec![(0, value)],
        }
    }

    pub(crate) fn one() -> Polynomial {
        Polynomial::constant(Gaussian::ONE)
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The value, if this is a constant (zero included).
    pub(crate) fn constant_value(&self) -> Option<Gaussian> {
        match self.terms.as_slice() {
            [] => Some(Gaussian::ZERO),
            [(0, value)] => Some(value.clone()),
            _ => None,
        }
    }

    pub(crate) fn is_one(&self) -> bool {
        matches!(self.terms.as_slice(), [(0, value)] if value.is_one())
    }

    pub(crate) fn negate(&self) -> Polynomial {
        Polynomial {
            terms: self
                .terms
                .iter()
                .map(|(key, value)| (*key, value.negate()))
                .collect(),
        }
    }

    /// `self · value · monomial(key)`.
    pub(crate) fn scale_shift(
        &self,
        value: &Gaussian,
        key: u64,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        let mut terms = Vec::with_capacity(self.terms.len());
        for (own, coefficient) in &self.terms {
            terms.push((own + key, coefficient.multiply(value, run)?));
        }
        Ok(Polynomial { terms })
    }
}

pub(crate) fn not_exact() -> Error {
    Error::new(
        ErrorKind::Internal,
        "a fraction-free elimination step did not divide exactly; please report this bug",
    )
}

/// The dense accumulator and the layout it serves.
pub(crate) struct Arithmetic<'r> {
    pub(crate) layout: Layout,
    pub(crate) run: &'r Run,
    slots: Vec<Gaussian>,
    marked: Vec<bool>,
    /// The hash-map accumulator, used instead when the key space is
    /// larger than [`DENSE_LIMIT`].
    sparse: Option<Box<Sparse>>,
    touched: Vec<u64>,
    heap: BinaryHeap<u64>,
}

impl<'r> Arithmetic<'r> {
    pub(crate) fn new(layout: Layout, run: &'r Run) -> Arithmetic<'r> {
        let sparse = (layout.space > DENSE_LIMIT).then(Box::<Sparse>::default);
        Arithmetic {
            layout,
            run,
            slots: Vec::new(),
            marked: Vec::new(),
            sparse,
            touched: Vec::new(),
            heap: BinaryHeap::new(),
        }
    }

    pub(crate) fn uses_sparse_accumulator(&self) -> bool {
        self.sparse.is_some()
    }

    /// Accumulate a signed sum of products before sorting the result.
    pub(crate) fn signed_dot<'p>(
        &mut self,
        terms: impl Iterator<Item = (&'p Polynomial, &'p Polynomial, bool)>,
    ) -> Result<Polynomial, Error> {
        if let Some(sparse) = &mut self.sparse {
            return sparse.signed_dot(terms, self.run);
        }
        for (a, b, subtract) in terms {
            self.accumulate(a, b, subtract)?;
        }
        if self.slots.is_empty() {
            return Ok(Polynomial::zero());
        }
        Ok(self.take())
    }

    fn ensure_slots(&mut self) {
        if self.slots.is_empty() {
            let space = self.layout.space();
            self.slots = vec![Gaussian::ZERO; space];
            self.marked = vec![false; space];
        }
    }

    fn slot(&mut self, key: u64) -> &mut Gaussian {
        let index = key as usize;
        if !self.marked[index] {
            self.marked[index] = true;
            self.touched.push(key);
        }
        &mut self.slots[index]
    }

    /// Adds `left · right` (negated if `negate`) to the accumulator.
    fn accumulate(
        &mut self,
        left: &Polynomial,
        right: &Polynomial,
        negate: bool,
    ) -> Result<(), Error> {
        self.ensure_slots();
        let run = self.run;
        for (left_key, left_value) in &left.terms {
            for (right_key, right_value) in &right.terms {
                let product = left_value.multiply(right_value, run)?;
                let slot = self.slot(left_key + right_key);
                *slot = if negate {
                    slot.subtract(&product)
                } else {
                    slot.add(&product)
                };
            }
        }
        Ok(())
    }

    /// The accumulated polynomial; the accumulator is left empty.
    fn take(&mut self) -> Polynomial {
        let mut touched = std::mem::take(&mut self.touched);
        touched.sort_unstable_by_key(|&key| std::cmp::Reverse(key));
        let mut terms = Vec::with_capacity(touched.len());
        for &key in &touched {
            let index = key as usize;
            self.marked[index] = false;
            let value = std::mem::replace(&mut self.slots[index], Gaussian::ZERO);
            if !value.is_zero() {
                terms.push((key, value));
            }
        }
        touched.clear();
        self.touched = touched;
        Polynomial { terms }
    }

    /// The accumulated polynomial divided by `divisor`, if that is exact;
    /// the accumulator is left empty either way. With a `limit`, a
    /// quotient term beyond it (in some variable's exponent) means the
    /// division is not exact.
    fn take_divided(
        &mut self,
        divisor: &Polynomial,
        limit: Option<u64>,
    ) -> Result<Option<Polynomial>, Error> {
        if divisor.is_one() {
            return Ok(Some(self.take()));
        }
        let Some((lead_key, lead)) = divisor.terms.first() else {
            return Err(Error::new(
                ErrorKind::Internal,
                "division by the zero polynomial",
            ));
        };
        let mut division = Division::new(lead);
        self.heap.extend(self.touched.drain(..));
        let mut quotient = Vec::new();
        let run = self.run;
        loop {
            let Some(key) = self.heap.pop() else {
                return Ok(Some(Polynomial { terms: quotient }));
            };
            let index = key as usize;
            if !self.marked[index] {
                continue;
            }
            self.marked[index] = false;
            let value = std::mem::replace(&mut self.slots[index], Gaussian::ZERO);
            if value.is_zero() {
                continue;
            }
            if !self.layout.divides(*lead_key, key)
                || limit.is_some_and(|limit| !self.layout.divides(key - lead_key, limit))
            {
                break;
            }
            let Some(coefficient) = division.divide_exact(&value, run)? else {
                break;
            };
            let shift = key - lead_key;
            for (divisor_key, divisor_value) in &divisor.terms[1..] {
                let product = coefficient.multiply(divisor_value, run)?;
                let target = (shift + divisor_key) as usize;
                if !self.marked[target] {
                    self.marked[target] = true;
                    self.heap.push(target as u64);
                }
                self.slots[target] = self.slots[target].subtract(&product);
            }
            quotient.push((shift, coefficient));
        }
        // Inexact division: clear the remaining slots in arbitrary order.
        for key in self.heap.drain() {
            let index = key as usize;
            self.marked[index] = false;
            self.slots[index] = Gaussian::ZERO;
        }
        Ok(None)
    }

    pub(crate) fn multiply(
        &mut self,
        left: &Polynomial,
        right: &Polynomial,
    ) -> Result<Polynomial, Error> {
        if left.is_zero() || right.is_zero() {
            return Ok(Polynomial::zero());
        }
        if let [(key, value)] = right.terms.as_slice() {
            return left.scale_shift(value, *key, self.run);
        }
        if let [(key, value)] = left.terms.as_slice() {
            return right.scale_shift(value, *key, self.run);
        }
        if let Some(sparse) = &mut self.sparse {
            return sparse.multiply(left, right, self.run);
        }
        self.accumulate(left, right, false)?;
        Ok(self.take())
    }

    /// `Σ left[k] · right[k]`.
    pub(crate) fn dot(
        &mut self,
        left: &[&Polynomial],
        right: &[&Polynomial],
    ) -> Result<Polynomial, Error> {
        if let Some(sparse) = &mut self.sparse {
            return sparse.dot(left, right, self.run);
        }
        for (a, b) in left.iter().zip(right) {
            self.accumulate(a, b, false)?;
        }
        if self.slots.is_empty() {
            return Ok(Polynomial::zero());
        }
        Ok(self.take())
    }

    /// `dividend / divisor`, if exact.
    pub(crate) fn divide_exact(
        &mut self,
        dividend: &Polynomial,
        divisor: &Polynomial,
    ) -> Result<Option<Polynomial>, Error> {
        if divisor.is_one() || dividend.is_zero() {
            return Ok(Some(dividend.clone()));
        }
        if let Some(value) = divisor.constant_value() {
            let mut division = Division::new(&value);
            let mut terms = Vec::with_capacity(dividend.terms.len());
            for (key, coefficient) in &dividend.terms {
                let Some(quotient) = division.divide_exact(coefficient, self.run)? else {
                    return Ok(None);
                };
                terms.push((*key, quotient));
            }
            return Ok(Some(Polynomial { terms }));
        }
        self.divide_within(dividend, divisor, None)
    }

    /// `dividend / divisor` if exact, for divisions that may well not be:
    /// quotient terms are kept within the degrees an exact quotient has
    /// (`deg dividend − deg divisor` in each variable), so no exponent
    /// ever exceeds its radix and the key arithmetic stays exact.
    pub(crate) fn divide_if_exact(
        &mut self,
        dividend: &Polynomial,
        divisor: &Polynomial,
    ) -> Result<Option<Polynomial>, Error> {
        if divisor.is_one() || dividend.is_zero() || divisor.constant_value().is_some() {
            return self.divide_exact(dividend, divisor);
        }
        let layout = &self.layout;
        let mut limit = 0;
        for variable in 0..layout.variables() {
            let degree = |p: &Polynomial| {
                p.terms
                    .iter()
                    .map(|(key, _)| layout.exponent(*key, variable))
                    .max()
                    .unwrap_or(0)
            };
            let Some(room) = degree(dividend).checked_sub(degree(divisor)) else {
                return Ok(None);
            };
            limit += layout.power_key(variable, room);
        }
        self.divide_within(dividend, divisor, Some(limit))
    }

    fn divide_within(
        &mut self,
        dividend: &Polynomial,
        divisor: &Polynomial,
        limit: Option<u64>,
    ) -> Result<Option<Polynomial>, Error> {
        if let Some(sparse) = &mut self.sparse {
            return sparse.divide_exact(dividend, divisor, &self.layout, limit, self.run);
        }
        self.ensure_slots();
        for (key, value) in &dividend.terms {
            *self.slot(*key) = value.clone();
        }
        self.take_divided(divisor, limit)
    }

    /// `(a·b − Σ left[i]·right[i]) / divisor`, if exact.
    pub(crate) fn back_substitute<'p>(
        &mut self,
        [a, b]: [&Polynomial; 2],
        products: impl Iterator<Item = (&'p Polynomial, &'p Polynomial)>,
        divisor: &Polynomial,
    ) -> Result<Option<Polynomial>, Error> {
        if let Some(sparse) = &mut self.sparse {
            return sparse.back_substitute([a, b], products, divisor, &self.layout, self.run);
        }
        self.accumulate(a, b, false)?;
        for (left, right) in products {
            self.accumulate(left, right, true)?;
        }
        self.take_divided(divisor, None)
    }

    /// `(a·b − c·d) / divisor`, which must divide exactly (a Bareiss step).
    pub(crate) fn cross(
        &mut self,
        a: &Polynomial,
        b: &Polynomial,
        c: &Polynomial,
        d: &Polynomial,
        divisor: &Polynomial,
    ) -> Result<Polynomial, Error> {
        if let Some(sparse) = &mut self.sparse {
            return sparse.cross([a, b, c, d], divisor, &self.layout, self.run);
        }
        self.accumulate(a, b, false)?;
        self.accumulate(c, d, true)?;
        self.take_divided(divisor, None)?.ok_or_else(not_exact)
    }

    /// The integer content (gcd of every coefficient part), positive.
    pub(crate) fn content(&self, polynomial: &Polynomial) -> Result<Wide, Error> {
        let mut content = Wide::ZERO;
        for (_, value) in &polynomial.terms {
            content = content.gcd(&value.re, self.run)?;
            content = content.gcd(&value.im, self.run)?;
            if content.is_one() {
                break;
            }
        }
        Ok(content)
    }
}
