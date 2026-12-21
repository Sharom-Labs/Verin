//! Exact fraction-free echelon checks on the same sparse column plans.

use super::Plan;
use crate::PolynomialError;
use crate::groebner::coefficients::{Coefficients, Integers};
use crate::groebner::reduction::Element;
use crate::groebner::reduction::normalize_content;
use verin_arithmetic::Integer;

impl Plan {
    pub(in crate::groebner::graded) fn verify(
        &self,
        ring: &Integers<'_>,
        elements: &[Element<Integer>],
    ) -> Result<bool, PolynomialError> {
        let n = self.columns.len();
        let mut echelon = vec![None; n];
        for row in &self.reducers {
            echelon[row.columns[0] as usize] = Some(row);
        }
        let mut scratch = vec![Integer::ZERO; n];
        // Normalization is optional for a zero check. On densely populated
        // rows a gcd and a full pass of exact divisions can cost more than the
        // ensuing cancellations save. Give modest coefficients a longer run,
        // but pull content forward when the pivot starts to grow.
        const MIN_CONTENT_INTERVAL: usize = 16;
        const MAX_CONTENT_INTERVAL: usize = 256;
        const LARGE_PIVOT_BITS: u64 = 1024;
        for (a, b) in &self.targets {
            ring.run().check()?;
            scratch.fill(Integer::ZERO);
            let f = &elements[a.element].polynomial;
            let g = &elements[b.element].polynomial;
            let (scale, multiplier) = ring.elimination(&f.coefficients[0], &g.coefficients[0])?;
            let negative = multiplier.negate();
            let mut end = 0;
            for (k, &c) in a.columns.iter().enumerate().skip(1) {
                scratch[c as usize] = ring.scale(scale.as_ref(), &f.coefficients[k])?;
                end = end.max(c as usize + 1);
            }
            for (k, &c) in b.columns.iter().enumerate().skip(1) {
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
                end = end.max(pivot.columns.last().copied().expect("nonzero row") as usize + 1);
                if let Some(s) = scale.as_ref() {
                    let mut start = index + 1;
                    for (&column, coefficient) in pivot.columns.iter().zip(&g.coefficients).skip(1)
                    {
                        let column = column as usize;
                        scale_run(&mut scratch[start..column], s, ring)?;
                        let slot = &mut scratch[column];
                        *slot = if slot.is_zero() {
                            negative.multiply(coefficient, ring.run)?
                        } else {
                            scaled_sum(ring, Some(s), slot, &negative, coefficient)?
                        };
                        start = column + 1;
                    }
                    scale_run(&mut scratch[start..end], s, ring)?;
                } else {
                    for (&column, coefficient) in pivot.columns.iter().zip(&g.coefficients).skip(1)
                    {
                        let slot = &mut scratch[column as usize];
                        *slot = scaled_sum(ring, None, slot, &negative, coefficient)?;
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
fn scaled_sum(
    ring: &Integers<'_>,
    scale: Option<&Integer>,
    value: &mut Integer,
    multiplier: &Integer,
    reducer: &Integer,
) -> Result<Integer, PolynomialError> {
    if value.bit_length() >= 64
        && !multiplier.is_zero()
        && let Some(result) = value.try_sum_products(scale, multiplier, reducer)
    {
        return Ok(result);
    }
    ring.scaled_sum_owned(scale, value, multiplier, reducer)
}
