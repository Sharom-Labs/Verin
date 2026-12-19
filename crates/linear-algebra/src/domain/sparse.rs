//! The hash-map accumulator, for key spaces too large for the dense array
//! (many variables, such as a matrix of distinct symbols). Same operations
//! and results as the dense accumulator in [`super::polynomial`]; kept
//! apart so the dense loops, the hot path, compile exactly as before.

use std::collections::{BinaryHeap, HashMap};

use verin_execution::Run;
use verin_kernel::{Error, ErrorKind};

use super::gaussian::{Division, Gaussian};
use super::key_hash::KeyHasher;
use super::polynomial::{Layout, Polynomial, not_exact};

#[derive(Default)]
pub(crate) struct Sparse {
    map: HashMap<u64, Gaussian, KeyHasher>,
    touched: Vec<u64>,
    heap: BinaryHeap<u64>,
}

impl Sparse {
    fn accumulate(
        &mut self,
        left: &Polynomial,
        right: &Polynomial,
        negate: bool,
        run: &Run,
    ) -> Result<(), Error> {
        for (left_key, left_value) in &left.terms {
            for (right_key, right_value) in &right.terms {
                let product = left_value.multiply(right_value, run)?;
                let key = left_key + right_key;
                let slot = self.map.entry(key).or_insert_with(|| {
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
        Ok(())
    }

    fn take(&mut self) -> Polynomial {
        let mut touched = std::mem::take(&mut self.touched);
        touched.sort_unstable_by_key(|&key| std::cmp::Reverse(key));
        let mut terms = Vec::with_capacity(touched.len());
        for &key in &touched {
            if let Some(value) = self.map.remove(&key)
                && !value.is_zero()
            {
                terms.push((key, value));
            }
        }
        touched.clear();
        self.touched = touched;
        Polynomial { terms }
    }

    /// The accumulated polynomial divided by `divisor`, largest key first,
    /// if that is exact; the accumulator is left empty either way.
    fn take_divided(
        &mut self,
        divisor: &Polynomial,
        layout: &Layout,
        limit: Option<u64>,
        run: &Run,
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
        loop {
            let Some(key) = self.heap.pop() else {
                return Ok(Some(Polynomial { terms: quotient }));
            };
            let Some(value) = self.map.remove(&key) else {
                continue;
            };
            if value.is_zero() {
                continue;
            }
            if !layout.divides(*lead_key, key)
                || limit.is_some_and(|limit| !layout.divides(key - lead_key, limit))
            {
                break;
            }
            let Some(coefficient) = division.divide_exact(&value, run)? else {
                break;
            };
            let shift = key - lead_key;
            for (divisor_key, divisor_value) in &divisor.terms[1..] {
                let product = coefficient.multiply(divisor_value, run)?;
                let target = shift + divisor_key;
                let heap = &mut self.heap;
                let slot = self.map.entry(target).or_insert_with(|| {
                    heap.push(target);
                    Gaussian::ZERO
                });
                *slot = slot.subtract(&product);
            }
            quotient.push((shift, coefficient));
        }
        // Inexact division: clear the remaining slots in arbitrary order.
        for key in self.heap.drain() {
            self.map.remove(&key);
        }
        Ok(None)
    }

    pub(crate) fn multiply(
        &mut self,
        left: &Polynomial,
        right: &Polynomial,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        self.accumulate(left, right, false, run)?;
        Ok(self.take())
    }

    pub(crate) fn signed_dot<'p>(
        &mut self,
        terms: impl Iterator<Item = (&'p Polynomial, &'p Polynomial, bool)>,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        for (a, b, subtract) in terms {
            self.accumulate(a, b, subtract, run)?;
        }
        Ok(self.take())
    }

    pub(crate) fn dot(
        &mut self,
        left: &[&Polynomial],
        right: &[&Polynomial],
        run: &Run,
    ) -> Result<Polynomial, Error> {
        for (a, b) in left.iter().zip(right) {
            self.accumulate(a, b, false, run)?;
        }
        Ok(self.take())
    }

    pub(crate) fn divide_exact(
        &mut self,
        dividend: &Polynomial,
        divisor: &Polynomial,
        layout: &Layout,
        limit: Option<u64>,
        run: &Run,
    ) -> Result<Option<Polynomial>, Error> {
        for (key, value) in &dividend.terms {
            self.map.insert(*key, value.clone());
            self.touched.push(*key);
        }
        self.take_divided(divisor, layout, limit, run)
    }

    /// `(a·b − Σ left[i]·right[i]) / divisor`, if exact.
    pub(crate) fn back_substitute<'p>(
        &mut self,
        [a, b]: [&Polynomial; 2],
        products: impl Iterator<Item = (&'p Polynomial, &'p Polynomial)>,
        divisor: &Polynomial,
        layout: &Layout,
        run: &Run,
    ) -> Result<Option<Polynomial>, Error> {
        self.accumulate(a, b, false, run)?;
        for (left, right) in products {
            self.accumulate(left, right, true, run)?;
        }
        self.take_divided(divisor, layout, None, run)
    }

    pub(crate) fn cross(
        &mut self,
        [a, b, c, d]: [&Polynomial; 4],
        divisor: &Polynomial,
        layout: &Layout,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        self.accumulate(a, b, false, run)?;
        self.accumulate(c, d, true, run)?;
        self.take_divided(divisor, layout, None, run)?
            .ok_or_else(not_exact)
    }
}
