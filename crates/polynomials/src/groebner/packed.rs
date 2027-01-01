//! Compact columns for the integer graded reverse lexicographic reducer.
//!
//! Store the total degree followed by `degree - exponent`, from last
//! variable to second. The first variable's exponent is determined by
//! total degree and the remaining exponents, so it need not take a field.
//! Unsigned comparisons still give the monomial order. The packed fields are
//! additive under monomial multiplication as long as the total degree fits.

use std::cmp::Ordering;

use super::coefficients::Coefficients;
use super::reduction::{
    COEFFICIENT_GROWTH_BITS, Divisors, Position, Reduction, STEPS_PER_CHECK, STEPS_PER_CONTENT,
    normalize_content,
};
use super::sparse::{MergeCoefficients, Sparse, quotient_into};
use super::work::{Meter, of_cancellation, of_content};
use crate::PolynomialError;

const MAX_WIDTH: usize = 13;

#[derive(Clone, Copy)]
pub(super) struct Layout {
    bits: u32,
    width: usize,
    mask: u64,
}

impl Layout {
    pub(super) fn for_row<V: Clone>(row: &Sparse<V>) -> Option<Self> {
        // Avoid the conversion and divisor cache on short rows.
        if row.len() < 48 || !(4..=MAX_WIDTH).contains(&row.width) {
            return None;
        }
        Self::for_width(row.width, row.leading()[0])
    }

    pub(super) fn for_width(width: usize, degree: u32) -> Option<Self> {
        if !(4..=MAX_WIDTH).contains(&width) {
            return None;
        }
        let bits = u64::BITS / (width as u32 - 1);
        let mask = (1u64 << bits) - 1;
        (u64::from(degree) <= mask).then_some(Self { bits, width, mask })
    }

    pub(super) fn degree_fits(self, degree: u32) -> bool {
        u64::from(degree) <= self.mask
    }

    pub(super) fn pack(self, row: &[u32]) -> u64 {
        let degree = row[0];
        let mut key = u64::from(degree);
        for &power in row[2..].iter().rev() {
            key = (key << self.bits) | u64::from(degree - power);
        }
        key
    }

    pub(super) fn unpack(self, mut key: u64, row: &mut [u32]) {
        let degree = (key >> (self.bits * (self.width as u32 - 2))) as u32;
        row[0] = degree;
        let mut first = degree;
        for power in &mut row[2..] {
            *power = degree - (key & self.mask) as u32;
            first -= *power;
            key >>= self.bits;
        }
        row[1] = first;
    }

    fn columns<V>(self, polynomial: &Sparse<V>) -> Vec<u64> {
        polynomial
            .exponents
            .chunks_exact(self.width)
            .map(|row| self.pack(row))
            .collect()
    }
}

struct Row<V> {
    columns: Vec<u64>,
    coefficients: Vec<V>,
}

impl<V: Clone> Row<V> {
    fn append_left<R: Coefficients<Value = V>>(
        &mut self,
        ring: &R,
        scale: Option<&V>,
        left: &mut Self,
        indices: std::ops::Range<usize>,
    ) -> Result<(), PolynomialError> {
        self.columns
            .extend_from_slice(&left.columns[indices.clone()]);
        left.coefficients
            .as_mut_slice()
            .append(ring, scale, indices, &mut self.coefficients)
    }

    /// Cancel one column, merging only the coefficients that share a column.
    #[allow(clippy::too_many_arguments)]
    fn cancel<R: Coefficients<Value = V>>(
        &mut self,
        ring: &R,
        left: &mut Self,
        index: usize,
        scale: Option<&V>,
        negative: &V,
        shift: u64,
        columns: &[u64],
        divisor: &[V],
    ) -> Result<(), PolynomialError> {
        self.columns.clear();
        self.coefficients.clear();
        let capacity = left.columns.len() + columns.len();
        self.columns.reserve(capacity);
        self.coefficients.reserve(capacity);
        self.append_left(ring, scale, left, 0..index)?;
        let (mut i, mut j) = (index + 1, 1);
        while i < left.columns.len() && j < columns.len() {
            // Every shifted tail term has degree at most the cancelled
            // term, so no field overflows and no inter-field carry occurs.
            let product = shift + columns[j];
            match left.columns[i].cmp(&product) {
                Ordering::Greater => {
                    let end = i + left.columns[i..].partition_point(|&k| k > product);
                    self.append_left(ring, scale, left, i..end)?;
                    i = end;
                }
                Ordering::Less => {
                    self.columns.push(product);
                    self.coefficients
                        .push(ring.scale(Some(negative), &divisor[j])?);
                    j += 1;
                }
                Ordering::Equal => {
                    let coefficient = left.coefficients.as_mut_slice().sum(
                        ring,
                        scale,
                        i,
                        negative,
                        &divisor[j],
                    )?;
                    if !ring.is_zero(&coefficient) {
                        self.columns.push(product);
                        self.coefficients.push(coefficient);
                    }
                    i += 1;
                    j += 1;
                }
            }
        }
        self.append_left(ring, scale, left, i..left.columns.len())?;
        for (&column, coefficient) in columns[j..].iter().zip(&divisor[j..]) {
            self.columns.push(shift + column);
            self.coefficients
                .push(ring.scale(Some(negative), coefficient)?);
        }
        Ok(())
    }
}

/// Same divisors, coefficient operations and traversal as the ordinary
/// reducer. Pack a divisor's columns once, the first time they are used.
pub(super) fn reduce<R: Coefficients, const CHECK_GROWTH: bool>(
    ring: &R,
    layout: Layout,
    polynomial: Sparse<R::Value>,
    from: Position,
    divisors: &Divisors<'_, R::Value>,
    meter: &Meter,
) -> Result<Reduction<Sparse<R::Value>>, PolynomialError> {
    let width = layout.width;
    let mut left = Row {
        columns: layout.columns(&polynomial),
        coefficients: polynomial.coefficients,
    };
    let mut exponents = polynomial.exponents;
    let mut scratch = Row {
        columns: Vec::new(),
        coefficients: Vec::new(),
    };
    let mut divisor_cache = vec![None; divisors.list.len()];
    let mut decoded = [0; MAX_WIDTH];
    let decoded = &mut decoded[..width];
    let mut quotient = Vec::new();
    let Position {
        mut index,
        mut steps,
    } = from;
    let mut paused = false;
    while index < left.columns.len() {
        layout.unpack(left.columns[index], decoded);
        let lead_bits = ring.leading_weight(&left.coefficients[index]);
        let Some(found) = divisors.find(ring, decoded, left.columns.len(), lead_bits) else {
            index += 1;
            continue;
        };
        steps += 1;
        if steps % STEPS_PER_CHECK == 0 {
            ring.run().check()?;
        }
        let g = &divisors.elements[divisors.list[found].element].polynomial;
        let leading = &g.coefficients[0];
        let divisor_bits = ring.leading_weight(leading);
        if CHECK_GROWTH
            && (lead_bits > COEFFICIENT_GROWTH_BITS || divisor_bits > COEFFICIENT_GROWTH_BITS)
        {
            return Ok(Reduction::TooWide);
        }
        meter.charge(of_cancellation(
            left.columns.len() + g.len(),
            lead_bits,
            divisor_bits,
        ));
        let (scale, multiplier) = ring.elimination(&left.coefficients[index], leading)?;
        quotient_into(decoded, g.leading(), &mut quotient);
        let columns = divisor_cache[found].get_or_insert_with(|| layout.columns(g));
        scratch.cancel(
            ring,
            &mut left,
            index,
            scale.as_ref(),
            &ring.negate(&multiplier),
            layout.pack(&quotient),
            columns,
            &g.coefficients,
        )?;
        std::mem::swap(&mut left, &mut scratch);
        // Drop any old terms which were not moved by the merge.
        scratch.coefficients.clear();
        if steps % STEPS_PER_CONTENT == 0 {
            meter.charge(of_content(left.columns.len(), lead_bits));
            normalize_content(ring, &mut left.coefficients)?;
        }
        if meter.is_exhausted() {
            paused = true;
            break;
        }
    }
    exponents.resize(left.columns.len() * width, 0);
    for (key, row) in left
        .columns
        .into_iter()
        .zip(exponents.chunks_exact_mut(width))
    {
        layout.unpack(key, row);
    }
    let polynomial = Sparse {
        width,
        exponents,
        coefficients: left.coefficients,
    };
    Ok(if paused {
        Reduction::Paused(polynomial, Position { index, steps })
    } else {
        Reduction::Finished(polynomial)
    })
}
