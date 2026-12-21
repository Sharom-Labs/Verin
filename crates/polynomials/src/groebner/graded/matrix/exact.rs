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
        let mut scratch = vec![Integer::ZERO; self.columns.len()];
        let mut limbs = Vec::new();
        // Normalization is optional for a zero check. On densely populated
        // rows a gcd and a full pass of exact divisions can cost more than the
        // ensuing cancellations save. Give modest coefficients a longer run,
        // but pull content forward when the pivot starts to grow.
        const MIN_CONTENT_INTERVAL: usize = 16;
        const MAX_CONTENT_INTERVAL: usize = 256;
        const LARGE_PIVOT_BITS: u64 = 1024;
        for (a, b) in &self.targets[range] {
            ring.run().check()?;
            scratch.fill(Integer::ZERO);
            let f = &elements[a.element].polynomial;
            let g = &elements[b.element].polynomial;
            let (scale, multiplier) = ring.elimination(&f.coefficients[0], &g.coefficients[0])?;
            let negative = multiplier.negate();
            let mut end = 0;
            for (k, &c) in self.row(a).iter().enumerate().skip(1) {
                scratch[c as usize] = ring.scale(scale.as_ref(), &f.coefficients[k])?;
                end = end.max(c as usize + 1);
            }
            for (k, &c) in self.row(b).iter().enumerate().skip(1) {
                let slot = &mut scratch[c as usize];
                *slot = std::mem::replace(slot, Integer::ZERO)
                    .add_owned(negative.multiply(&g.coefficients[k], ring.run)?);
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
                    normalize_content(ring, &mut scratch[index..end])?;
                    last_content = steps;
                }
                let g = &elements[pivot.element].polynomial;
                let (scale, multiplier) = ring.elimination(&scratch[index], &g.coefficients[0])?;
                let negative = multiplier.negate();
                scratch[index] = Integer::ZERO;
                end = end.max(self.row(pivot).last().copied().expect("nonzero row") as usize + 1);
                if let Some(s) = scale.as_ref() {
                    let mut start = index + 1;
                    for (&column, coefficient) in
                        self.row(pivot).iter().zip(&g.coefficients).skip(1)
                    {
                        let column = column as usize;
                        scale_run(&mut scratch[start..column], s, ring)?;
                        let slot = &mut scratch[column];
                        if slot.is_zero() {
                            *slot = negative.multiply(coefficient, ring.run)?;
                        } else {
                            assign_sum(ring, Some(s), slot, &negative, coefficient, &mut limbs)?;
                        }
                        start = column + 1;
                    }
                    scale_run(&mut scratch[start..end], s, ring)?;
                } else {
                    for (&column, coefficient) in
                        self.row(pivot).iter().zip(&g.coefficients).skip(1)
                    {
                        let slot = &mut scratch[column as usize];
                        assign_sum(ring, None, slot, &negative, coefficient, &mut limbs)?;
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

fn scale_run(
    row: &mut [Integer],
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

/// The fit check is only a scheduling decision: both paths compute the
/// same exact signed sum, and a wide result is never truncated.
fn assign_sum(
    ring: &Integers<'_>,
    scale: Option<&Integer>,
    value: &mut Integer,
    multiplier: &Integer,
    reducer: &Integer,
    limbs: &mut Vec<u64>,
) -> Result<(), PolynomialError> {
    if let Some(left) = value.to_i64() {
        if let (Some(scale), Some(factor), Some(right)) = (
            scale.map_or(Some(1), Integer::to_i64),
            multiplier.to_i64(),
            reducer.to_i64(),
        ) && let Some(sum) = (i128::from(left) * i128::from(scale))
            .checked_add(i128::from(factor) * i128::from(right))
        {
            *value = Integer::from_i128(sum);
            return Ok(());
        }
    } else if value.try_assign_sum_products(scale, multiplier, reducer, limbs) {
        return Ok(());
    }
    *value = ring.scaled_sum_owned(scale, value, multiplier, reducer)?;
    Ok(())
}
