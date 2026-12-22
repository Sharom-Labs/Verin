//! Exact fraction-free echelon checks on the same sparse column plans.

use std::ops::Range;

use super::{Placed, Plan};
use crate::PolynomialError;
use crate::groebner::coefficients::{Coefficients, Integers};
use crate::groebner::reduction::Element;
use crate::groebner::reduction::normalize_content;
use verin_arithmetic::Integer;
use verin_execution::first_in_order;

impl Plan {
    pub(in crate::groebner::graded) fn verify(
        &self,
        ring: &Integers<'_>,
        elements: &[Element<Integer>],
    ) -> Result<bool, PolynomialError> {
        let n = self.columns.len();
        let mut echelon = vec![None; n];
        for row in &self.reducers {
            echelon[self.row(row)[0] as usize] = Some(row);
        }
        let run = ring.run();
        if run.threads() > 1
            && self.targets.len() >= 16
            && self.entries.saturating_mul(self.targets.len()) >= 8_000_000
            && run.limits().memory_limit.is_none()
            && run.limits().memory_limit_engine.is_none()
        {
            // All targets reduce against the same *old* pivots. No target
            // modifies the plan or supplies a pivot to another target.
            let chunk = self.targets.len().div_ceil(run.threads().saturating_mul(4));
            let ranges: Vec<_> = (0..self.targets.len())
                .step_by(chunk)
                .map(|start| start..(start + chunk).min(self.targets.len()))
                .collect();
            let invalid = first_in_order(run, &ranges, |child, _, range| {
                let ring = Integers { run: child };
                self.verify_range(&ring, elements, &echelon, range.clone())
                    .map(|valid| (!valid).then_some(()))
            })?;
            return Ok(invalid.is_none());
        }
        self.verify_range(ring, elements, &echelon, 0..self.targets.len())
    }

    fn verify_range(
        &self,
        ring: &Integers<'_>,
        elements: &[Element<Integer>],
        echelon: &[Option<&Placed>],
        range: Range<usize>,
    ) -> Result<bool, PolynomialError> {
        if self.entries >= 32_768 && self.targets.len() >= 8 {
            self.verify_targets::<Inline>(ring, elements, echelon, range)
        } else {
            self.verify_targets::<Integer>(ring, elements, echelon, range)
        }
    }

    fn verify_targets<C: Cell>(
        &self,
        ring: &Integers<'_>,
        elements: &[Element<Integer>],
        echelon: &[Option<&Placed>],
        range: Range<usize>,
    ) -> Result<bool, PolynomialError> {
        let mut scratch = vec![C::zero(); self.columns.len()];
        // Normalization is optional for a zero check. On densely populated
        // rows a gcd and a full pass of exact divisions can cost more than the
        // ensuing cancellations save. Give modest coefficients a longer run,
        // but pull content forward when the pivot starts to grow.
        const MIN_CONTENT_INTERVAL: usize = 16;
        const MAX_CONTENT_INTERVAL: usize = 256;
        const LARGE_PIVOT_BITS: u64 = 1024;
        for (a, b) in &self.targets[range] {
            ring.run().check()?;
            scratch.fill(C::zero());
            let f = &elements[a.element].polynomial;
            let g = &elements[b.element].polynomial;
            let (scale, multiplier) = ring.elimination(&f.coefficients[0], &g.coefficients[0])?;
            let negative = multiplier.negate();
            let mut end = 0;
            for (k, &c) in self.row(a).iter().enumerate().skip(1) {
                scratch[c as usize] =
                    C::from_integer(ring.scale(scale.as_ref(), &f.coefficients[k])?);
                end = end.max(c as usize + 1);
            }
            for (k, &c) in self.row(b).iter().enumerate().skip(1) {
                let slot = &mut scratch[c as usize];
                slot.add_product(ring, None, &negative, &g.coefficients[k])?;
                end = end.max(c as usize + 1);
            }
            let mut index = 0;
            let mut steps = 0usize;
            let mut last_content = 0;
            while index < end {
                if scratch[index].is_zero() {
                    index += 1;
                    continue;
                }
                let Some(pivot) = echelon[index] else {
                    return Ok(false);
                };
                let since_content = steps - last_content;
                if since_content >= MAX_CONTENT_INTERVAL
                    || (since_content >= MIN_CONTENT_INTERVAL
                        && scratch[index].bit_length() > LARGE_PIVOT_BITS)
                {
                    C::normalize(ring, &mut scratch[index..end])?;
                    last_content = steps;
                }
                let g = &elements[pivot.element].polynomial;
                let lead = std::mem::replace(&mut scratch[index], C::zero()).into_integer();
                let (scale, multiplier) = ring.elimination(&lead, &g.coefficients[0])?;
                let negative = multiplier.negate();
                end = end.max(self.row(pivot).last().copied().expect("nonzero row") as usize + 1);
                if let Some(s) = scale.as_ref() {
                    let mut start = index + 1;
                    for (&column, coefficient) in
                        self.row(pivot).iter().zip(&g.coefficients).skip(1)
                    {
                        let column = column as usize;
                        C::scale_run(&mut scratch[start..column], s, ring)?;
                        let slot = &mut scratch[column];
                        slot.add_product(ring, Some(s), &negative, coefficient)?;
                        start = column + 1;
                    }
                    C::scale_run(&mut scratch[start..end], s, ring)?;
                } else {
                    for (&column, coefficient) in
                        self.row(pivot).iter().zip(&g.coefficients).skip(1)
                    {
                        let slot = &mut scratch[column as usize];
                        slot.add_product(ring, None, &negative, coefficient)?;
                    }
                }
                steps += 1;
                if steps.is_multiple_of(64) {
                    ring.run().check()?;
                }
                index += 1;
            }
        }
        Ok(true)
    }
}

trait Cell: Clone {
    fn zero() -> Self;
    fn from_integer(value: Integer) -> Self;
    fn into_integer(self) -> Integer;
    fn is_zero(&self) -> bool;
    fn bit_length(&self) -> u64;
    fn normalize(ring: &Integers<'_>, row: &mut [Self]) -> Result<(), PolynomialError>;
    fn scale_run(
        row: &mut [Self],
        scale: &Integer,
        ring: &Integers<'_>,
    ) -> Result<(), PolynomialError>;
    fn add_product(
        &mut self,
        ring: &Integers<'_>,
        scale: Option<&Integer>,
        factor: &Integer,
        value: &Integer,
    ) -> Result<(), PolynomialError>;
}

impl Cell for Integer {
    fn zero() -> Self {
        Self::ZERO
    }
    fn from_integer(value: Integer) -> Self {
        value
    }
    fn into_integer(self) -> Integer {
        self
    }
    fn is_zero(&self) -> bool {
        self.is_zero()
    }
    fn bit_length(&self) -> u64 {
        self.bit_length()
    }
    fn normalize(ring: &Integers<'_>, row: &mut [Self]) -> Result<(), PolynomialError> {
        normalize_content(ring, row)
    }
    fn scale_run(
        row: &mut [Self],
        scale: &Integer,
        ring: &Integers<'_>,
    ) -> Result<(), PolynomialError> {
        for value in row {
            if !value.is_zero() {
                value.multiply_assign(scale, ring.run)?;
            }
        }
        Ok(())
    }
    fn add_product(
        &mut self,
        ring: &Integers<'_>,
        scale: Option<&Integer>,
        factor: &Integer,
        value: &Integer,
    ) -> Result<(), PolynomialError> {
        *self = if self.is_zero() && scale.is_some() {
            factor.multiply(value, ring.run)?
        } else {
            scaled_sum(ring, scale, self, factor, value)?
        };
        Ok(())
    }
}

/// Keep medium intermediate coefficients inline. Checked operations promote
/// to the ordinary exact integers, including when the two products cancel
/// back into the inline interval after a wide intermediate.
#[derive(Clone)]
enum Inline {
    Word(i128),
    Wide(Integer),
}

impl Cell for Inline {
    fn zero() -> Self {
        Self::Word(0)
    }
    fn from_integer(value: Integer) -> Self {
        value
            .to_i128()
            .map_or_else(|| Self::Wide(value), Self::Word)
    }
    fn into_integer(self) -> Integer {
        match self {
            Self::Word(v) => Integer::from_i128(v),
            Self::Wide(v) => v,
        }
    }
    fn is_zero(&self) -> bool {
        matches!(self, Self::Word(0))
    }
    fn bit_length(&self) -> u64 {
        match self {
            Self::Word(v) => u64::from(128 - v.unsigned_abs().leading_zeros()),
            Self::Wide(v) => v.bit_length(),
        }
    }
    fn normalize(ring: &Integers<'_>, row: &mut [Self]) -> Result<(), PolynomialError> {
        let mut values: Vec<_> = row
            .iter_mut()
            .map(|v| std::mem::replace(v, Self::zero()).into_integer())
            .collect();
        normalize_content(ring, &mut values)?;
        for (slot, value) in row.iter_mut().zip(values) {
            *slot = Self::from_integer(value);
        }
        Ok(())
    }
    fn scale_run(
        row: &mut [Self],
        scale: &Integer,
        ring: &Integers<'_>,
    ) -> Result<(), PolynomialError> {
        let word = scale.to_i128();
        for value in row {
            if value.is_zero() {
                continue;
            }
            if let (Self::Word(x), Some(s)) = (&*value, word)
                && let Some(v) = x.checked_mul(s)
            {
                *value = Self::Word(v);
            } else {
                let mut v = std::mem::replace(value, Self::zero()).into_integer();
                v.multiply_assign(scale, ring.run)?;
                *value = Self::from_integer(v);
            }
        }
        Ok(())
    }
    fn add_product(
        &mut self,
        ring: &Integers<'_>,
        scale: Option<&Integer>,
        factor: &Integer,
        value: &Integer,
    ) -> Result<(), PolynomialError> {
        if let Self::Word(a) = *self
            && let (Some(s), Some(t), Some(b)) = (
                scale.map_or(Some(1), Integer::to_i128),
                factor.to_i128(),
                value.to_i128(),
            )
            && let Some(sum) = a
                .checked_mul(s)
                .and_then(|v| v.checked_add(t.checked_mul(b)?))
        {
            *self = Self::Word(sum);
        } else {
            let mut left = std::mem::replace(self, Self::zero()).into_integer();
            *self = Self::from_integer(scaled_sum(ring, scale, &mut left, factor, value)?);
        }
        Ok(())
    }
}

/// The fit check is only a scheduling decision: both paths compute the
/// same exact signed sum, and a wide result is never truncated.
fn scaled_sum(
    ring: &Integers<'_>,
    scale: Option<&Integer>,
    value: &mut Integer,
    multiplier: &Integer,
    reducer: &Integer,
) -> Result<Integer, PolynomialError> {
    if let Some(left) = value.to_i64() {
        if let (Some(scale), Some(factor), Some(right)) = (
            scale.map_or(Some(1), Integer::to_i64),
            multiplier.to_i64(),
            reducer.to_i64(),
        ) && let Some(sum) = (i128::from(left) * i128::from(scale))
            .checked_add(i128::from(factor) * i128::from(right))
        {
            return Ok(Integer::from_i128(sum));
        }
    } else if let Some(result) = value.try_sum_products(scale, multiplier, reducer) {
        return Ok(result);
    }
    ring.scaled_sum_owned(scale, value, multiplier, reducer)
}
