//! Sparse polynomials over the Gaussian integers, in a fixed set of
//! variables with known degree bounds.
//!
//! An exponent vector packs into one key in mixed radix, variable 0 most
//! significant, each variable's radix one more than twice the largest
//! degree any value of the computation can reach. Then the product of two
//! monomials is the sum of their keys (no digit ever carries) and the
//! lexicographic order is the order of the keys. Products and exact
//! quotients accumulate by key ([`Arithmetic`]): in a dense array indexed by
//! key when the key space is small, so no sorting or hashing happens inside
//! the loops, else in a hash map (many variables, such as a matrix of
//! distinct symbols).

use std::collections::{BinaryHeap, HashMap};

use cedar_execution::Run;
use cedar_kernel::{Error, ErrorKind};

use super::gaussian::Gaussian;
use super::wide::Wide;

/// The largest key space the dense accumulator serves; larger ones
/// accumulate in a hash map.
const DENSE_LIMIT: u64 = 1 << 16;

/// The largest key space at all (sums of two keys stay far from overflow);
/// larger domains use the expression path.
const SPACE_LIMIT: u64 = 1 << 48;

/// How exponent vectors pack into keys.
#[derive(Clone, Debug)]
pub(crate) struct Layout {
    radices: Vec<u64>,
    strides: Vec<u64>,
    pub(crate) space: u64,
}

impl Layout {
    /// The layout for these radices, or `None` if the key space is larger
    /// than `SPACE_LIMIT`.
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

    /// The key of `exponent` in variable `variable` alone.
    pub(crate) fn power_key(&self, variable: usize, exponent: u64) -> u64 {
        self.strides[variable] * exponent
    }

    /// The exponent of `variable` in `key`.
    pub(crate) fn exponent(&self, key: u64, variable: usize) -> u64 {
        (key / self.strides[variable]) % self.radices[variable]
    }

    /// Whether the monomial `divisor` divides the monomial `key`.
    fn divides(&self, divisor: u64, key: u64) -> bool {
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

fn not_exact() -> Error {
    Error::new(
        ErrorKind::Internal,
        "a fraction-free elimination step did not divide exactly; please report this bug",
    )
}

/// Where accumulated coefficients live, by key.
enum Slots {
    /// Not allocated yet.
    Empty,
    /// Indexed by key, with a mark for each key in use.
    Dense {
        values: Vec<Gaussian>,
        marked: Vec<bool>,
    },
    /// The keys in use.
    Sparse(HashMap<u64, Gaussian>),
}

/// The accumulator and the layout it serves.
pub(crate) struct Arithmetic<'r> {
    pub(crate) layout: Layout,
    pub(crate) run: &'r Run,
    slots: Slots,
    touched: Vec<u64>,
    heap: BinaryHeap<u64>,
}

impl<'r> Arithmetic<'r> {
    pub(crate) fn new(layout: Layout, run: &'r Run) -> Arithmetic<'r> {
        Arithmetic {
            layout,
            run,
            slots: Slots::Empty,
            touched: Vec::new(),
            heap: BinaryHeap::new(),
        }
    }

    fn ensure_slots(&mut self) {
        if matches!(self.slots, Slots::Empty) {
            let space = self.layout.space;
            self.slots = if space <= DENSE_LIMIT {
                Slots::Dense {
                    values: vec![Gaussian::ZERO; space as usize],
                    marked: vec![false; space as usize],
                }
            } else {
                Slots::Sparse(HashMap::new())
            };
        }
    }

    /// The coefficient at `key`, marked in use (and recorded as touched).
    fn slot(&mut self, key: u64) -> &mut Gaussian {
        match &mut self.slots {
            Slots::Dense { values, marked } => {
                let index = key as usize;
                if !marked[index] {
                    marked[index] = true;
                    self.touched.push(key);
                }
                &mut values[index]
            }
            Slots::Sparse(map) => map.entry(key).or_insert_with(|| {
                self.touched.push(key);
                Gaussian::ZERO
            }),
            Slots::Empty => unreachable!("slots are allocated before use"),
        }
    }

    /// Whether `key` is in use.
    fn is_marked(&self, key: u64) -> bool {
        match &self.slots {
            Slots::Dense { marked, .. } => marked[key as usize],
            Slots::Sparse(map) => map.contains_key(&key),
            Slots::Empty => false,
        }
    }

    /// Takes the coefficient at `key` out (zero if not in use); `key` is
    /// then no longer in use.
    fn remove(&mut self, key: u64) -> Gaussian {
        match &mut self.slots {
            Slots::Dense { values, marked } => {
                marked[key as usize] = false;
                std::mem::replace(&mut values[key as usize], Gaussian::ZERO)
            }
            Slots::Sparse(map) => map.remove(&key).unwrap_or(Gaussian::ZERO),
            Slots::Empty => Gaussian::ZERO,
        }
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
            let value = self.remove(key);
            if !value.is_zero() {
                terms.push((key, value));
            }
        }
        touched.clear();
        self.touched = touched;
        Polynomial { terms }
    }

    /// The accumulated polynomial divided by `divisor`, if that is exact;
    /// the accumulator is left empty either way.
    fn take_divided(&mut self, divisor: &Polynomial) -> Result<Option<Polynomial>, Error> {
        if divisor.is_one() {
            return Ok(Some(self.take()));
        }
        let Some((lead_key, lead)) = divisor.terms.first() else {
            return Err(Error::new(
                ErrorKind::Internal,
                "division by the zero polynomial",
            ));
        };
        self.heap.extend(self.touched.drain(..));
        let mut quotient = Vec::new();
        let mut exact = true;
        let run = self.run;
        while let Some(key) = self.heap.pop() {
            if !self.is_marked(key) {
                continue;
            }
            let value = self.remove(key);
            if value.is_zero() || !exact {
                continue;
            }
            if !self.layout.divides(*lead_key, key) {
                exact = false;
                continue;
            }
            let Some(coefficient) = value.divide_exact(lead, run)? else {
                exact = false;
                continue;
            };
            let shift = key - lead_key;
            for (divisor_key, divisor_value) in &divisor.terms[1..] {
                let product = coefficient.multiply(divisor_value, run)?;
                let target = shift + divisor_key;
                if !self.is_marked(target) {
                    self.heap.push(target);
                }
                let slot = self.slot(target);
                *slot = slot.subtract(&product);
            }
            quotient.push((shift, coefficient));
        }
        // Every key went through the heap and is no longer in use.
        self.touched.clear();
        Ok(exact.then_some(Polynomial { terms: quotient }))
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
        self.accumulate(left, right, false)?;
        Ok(self.take())
    }

    /// `Σ left[k] · right[k]`.
    pub(crate) fn dot(
        &mut self,
        left: &[&Polynomial],
        right: &[&Polynomial],
    ) -> Result<Polynomial, Error> {
        for (a, b) in left.iter().zip(right) {
            self.accumulate(a, b, false)?;
        }
        if matches!(self.slots, Slots::Empty) {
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
            let mut terms = Vec::with_capacity(dividend.terms.len());
            for (key, coefficient) in &dividend.terms {
                let Some(quotient) = coefficient.divide_exact(&value, self.run)? else {
                    return Ok(None);
                };
                terms.push((*key, quotient));
            }
            return Ok(Some(Polynomial { terms }));
        }
        self.ensure_slots();
        for (key, value) in &dividend.terms {
            *self.slot(*key) = value.clone();
        }
        self.take_divided(divisor)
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
        self.accumulate(a, b, false)?;
        self.accumulate(c, d, true)?;
        self.take_divided(divisor)?.ok_or_else(not_exact)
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
