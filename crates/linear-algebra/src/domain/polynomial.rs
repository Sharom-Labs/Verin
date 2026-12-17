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

/// The accumulator and the layout it serves: coefficients by key in a
/// dense array (with a mark for each key in use) when the key space is at
/// most [`DENSE_LIMIT`], else in a hash map. Each operation branches once
/// on which; the dense loops are the hot path.
pub(crate) struct Arithmetic<'r> {
    pub(crate) layout: Layout,
    pub(crate) run: &'r Run,
    slots: Vec<Gaussian>,
    marked: Vec<bool>,
    sparse: Option<HashMap<u64, Gaussian>>,
    touched: Vec<u64>,
    heap: BinaryHeap<u64>,
}

impl<'r> Arithmetic<'r> {
    pub(crate) fn new(layout: Layout, run: &'r Run) -> Arithmetic<'r> {
        let sparse = (layout.space > DENSE_LIMIT).then(HashMap::new);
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

    fn ensure_slots(&mut self) {
        if self.sparse.is_none() && self.slots.is_empty() {
            let space = self.layout.space as usize;
            self.slots = vec![Gaussian::ZERO; space];
            self.marked = vec![false; space];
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
        if let Some(map) = &mut self.sparse {
            for (left_key, left_value) in &left.terms {
                for (right_key, right_value) in &right.terms {
                    let product = left_value.multiply(right_value, run)?;
                    let key = left_key + right_key;
                    let slot = map.entry(key).or_insert_with(|| {
                        self.touched.push(key);
                        Gaussian::ZERO
                    });
                    *slot = if negate {
                        slot.subtract(&product)
                    } else {
                        slot.add(&product)
                    };
                }
            }
            return Ok(());
        }
        for (left_key, left_value) in &left.terms {
            for (right_key, right_value) in &right.terms {
                let product = left_value.multiply(right_value, run)?;
                let index = (left_key + right_key) as usize;
                if !self.marked[index] {
                    self.marked[index] = true;
                    self.touched.push(index as u64);
                }
                let slot = &mut self.slots[index];
                *slot = if negate {
                    slot.subtract(&product)
                } else {
                    slot.add(&product)
                };
            }
        }
        Ok(())
    }

    /// Takes the coefficient at `key` out (zero if not in use).
    fn remove(&mut self, key: u64) -> Gaussian {
        if let Some(map) = &mut self.sparse {
            return map.remove(&key).unwrap_or(Gaussian::ZERO);
        }
        let index = key as usize;
        self.marked[index] = false;
        std::mem::replace(&mut self.slots[index], Gaussian::ZERO)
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
        if let Some(map) = &mut self.sparse {
            return divide_sparse(map, &mut self.heap, &self.layout, divisor, self.run);
        }
        let mut quotient = Vec::new();
        let mut exact = true;
        let run = self.run;
        while let Some(key) = self.heap.pop() {
            let index = key as usize;
            if !self.marked[index] {
                continue;
            }
            self.marked[index] = false;
            let value = std::mem::replace(&mut self.slots[index], Gaussian::ZERO);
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
                let target = (shift + divisor_key) as usize;
                if !self.marked[target] {
                    self.marked[target] = true;
                    self.heap.push(target as u64);
                }
                self.slots[target] = self.slots[target].subtract(&product);
            }
            quotient.push((shift, coefficient));
        }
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
        if self.touched.is_empty() {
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
            match &mut self.sparse {
                Some(map) => {
                    map.insert(*key, value.clone());
                }
                None => {
                    self.slots[*key as usize] = value.clone();
                    self.marked[*key as usize] = true;
                }
            }
            self.touched.push(*key);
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

/// [`Arithmetic::take_divided`] over the hash map: divides the stored
/// polynomial (its keys all in `heap`) by `divisor` (nonzero), largest key
/// first; `None` if inexact. The map is left empty either way.
fn divide_sparse(
    map: &mut HashMap<u64, Gaussian>,
    heap: &mut BinaryHeap<u64>,
    layout: &Layout,
    divisor: &Polynomial,
    run: &Run,
) -> Result<Option<Polynomial>, Error> {
    let (lead_key, lead) = &divisor.terms[0];
    let mut quotient = Vec::new();
    let mut exact = true;
    while let Some(key) = heap.pop() {
        let Some(value) = map.remove(&key) else {
            continue;
        };
        if value.is_zero() || !exact {
            continue;
        }
        if !layout.divides(*lead_key, key) {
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
            let slot = map.entry(shift + divisor_key).or_insert_with(|| {
                heap.push(shift + divisor_key);
                Gaussian::ZERO
            });
            *slot = slot.subtract(&product);
        }
        quotient.push((shift, coefficient));
    }
    Ok(exact.then_some(Polynomial { terms: quotient }))
}
