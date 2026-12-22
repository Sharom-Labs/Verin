//! The working representation of the Gröbner basis code: a polynomial as
//! flat exponent rows and a coefficient vector, terms in decreasing
//! monomial order.
//!
//! Each row is `[d, e_1, ..., e_n]` with `d` the total degree, so
//! multiplying monomials adds rows entry by entry (degree included), and
//! graded lexicographic order is plain slice order.

use std::cmp::Ordering;

use crate::{MonomialOrder, PolynomialError};

use super::coefficients::Coefficients;

/// Compares two rows `[d, e_1, ..., e_n]` in `order`.
pub(crate) fn compare(order: MonomialOrder, left: &[u32], right: &[u32]) -> Ordering {
    match order {
        MonomialOrder::Lexicographic => left[1..].cmp(&right[1..]),
        MonomialOrder::GradedLexicographic => left.cmp(right),
        MonomialOrder::GradedReverseLexicographic => {
            if left[0] != right[0] {
                return left[0].cmp(&right[0]);
            }
            // From the last variable, the smaller exponent is the larger
            // monomial.
            let mut index = left.len();
            while index > 1 {
                index -= 1;
                if left[index] != right[index] {
                    return right[index].cmp(&left[index]);
                }
            }
            Ordering::Equal
        }
    }
}

/// Whether the row `divisor` divides the row `row`.
pub(crate) fn divides(divisor: &[u32], row: &[u32]) -> bool {
    if divisor[0] > row[0] {
        return false;
    }
    let mut index = 1;
    while index < divisor.len() {
        if divisor[index] > row[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// One bit per variable (modulo 64) whose exponent is positive: a row can
/// divide another only if its mask is contained in the other's.
pub(crate) fn mask(row: &[u32]) -> u64 {
    let mut bits = 0u64;
    let mut index = 1;
    while index < row.len() {
        if row[index] > 0 {
            bits |= 1 << ((index - 1) % 64);
        }
        index += 1;
    }
    bits
}

/// `row / divisor` into `quotient` (the divisor divides the row).
pub(crate) fn quotient_into(row: &[u32], divisor: &[u32], quotient: &mut Vec<u32>) {
    quotient.clear();
    let mut index = 0;
    while index < row.len() {
        quotient.push(row[index] - divisor[index]);
        index += 1;
    }
}

/// The least common multiple of two rows, if its total degree fits.
pub(crate) fn least_common_multiple(left: &[u32], right: &[u32]) -> Option<Vec<u32>> {
    let mut result = Vec::with_capacity(left.len());
    result.push(0);
    let mut degree = 0u32;
    let mut index = 1;
    while index < left.len() {
        let exponent = left[index].max(right[index]);
        degree = degree.checked_add(exponent)?;
        result.push(exponent);
        index += 1;
    }
    result[0] = degree;
    Some(result)
}

/// Whether two rows share no variable.
pub(crate) fn coprime(left: &[u32], right: &[u32]) -> bool {
    let mut index = 1;
    while index < left.len() {
        if left[index] > 0 && right[index] > 0 {
            return false;
        }
        index += 1;
    }
    true
}

/// `left * right` into `product`; exponents beyond `u32` are an error.
pub(super) fn product_into(
    left: &[u32],
    right: &[u32],
    product: &mut [u32],
) -> Result<(), PolynomialError> {
    let degree = left[0]
        .checked_add(right[0])
        .ok_or(PolynomialError::ExponentOverflow)?;
    product[0] = degree;
    // Every exponent is bounded by its row's total degree. Once the
    // degree sum is known to fit, no exponent sum can overflow.
    for ((slot, &a), &b) in product[1..].iter_mut().zip(&left[1..]).zip(&right[1..]) {
        *slot = a + b;
    }
    Ok(())
}

/// A polynomial as rows of width `variables + 1` and coefficients, terms
/// strictly decreasing, coefficients nonzero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Sparse<V> {
    pub width: usize,
    pub exponents: Vec<u32>,
    pub coefficients: Vec<V>,
}

impl<V: Clone> Sparse<V> {
    pub fn zero(width: usize) -> Sparse<V> {
        Sparse {
            width,
            exponents: Vec::new(),
            coefficients: Vec::new(),
        }
    }

    pub fn with_capacity(width: usize, terms: usize) -> Sparse<V> {
        Sparse {
            width,
            exponents: Vec::with_capacity(terms * width),
            coefficients: Vec::with_capacity(terms),
        }
    }

    /// A copy with the same terms sorted in another monomial order.
    pub(super) fn reordered(&self, order: MonomialOrder) -> Self {
        let mut indices: Vec<_> = (0..self.len()).collect();
        indices.sort_unstable_by(|&a, &b| compare(order, self.row(b), self.row(a)));
        let mut result = Self::with_capacity(self.width, indices.len());
        for i in indices {
            result.push(self.row(i), self.coefficients[i].clone());
        }
        result
    }

    pub fn len(&self) -> usize {
        self.coefficients.len()
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    pub fn row(&self, index: usize) -> &[u32] {
        &self.exponents[index * self.width..(index + 1) * self.width]
    }

    /// The leading row; the polynomial must be nonzero.
    pub fn leading(&self) -> &[u32] {
        self.row(0)
    }

    #[inline]
    pub fn push(&mut self, row: &[u32], coefficient: V) {
        self.exponents.extend_from_slice(row);
        self.coefficients.push(coefficient);
    }

    /// Whether the only term is a constant.
    pub fn is_constant(&self) -> bool {
        self.len() == 1 && self.exponents[0] == 0
    }

    /// `monomial * self`.
    pub fn shifted(&self, monomial: &[u32]) -> Result<Sparse<V>, PolynomialError> {
        let mut result = Sparse::with_capacity(self.width, self.len());
        let mut product = vec![0; self.width];
        let mut index = 0;
        while index < self.len() {
            product_into(monomial, self.row(index), &mut product)?;
            result.push(&product, self.coefficients[index].clone());
            index += 1;
        }
        Ok(result)
    }
}

/// `s * p - t * monomial * g`, where the terms of `p` before `start` are
/// only scaled by `s` (none of `monomial * g` reaches them) and, when
/// `cancels`, `p`'s term at `start` cancels `monomial * g`'s leading term.
/// `s = None` means one.
#[allow(clippy::too_many_arguments)]
pub(crate) fn combine<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    s: Option<&R::Value>,
    p: &Sparse<R::Value>,
    start: usize,
    cancels: bool,
    t: &R::Value,
    monomial: &[u32],
    g: &Sparse<R::Value>,
) -> Result<Sparse<R::Value>, PolynomialError> {
    let mut result = Sparse::zero(p.width);
    let mut product = vec![0; p.width];
    combine_into(
        ring,
        order,
        s,
        &p.exponents,
        &p.coefficients[..],
        start,
        cancels,
        t,
        monomial,
        g,
        &mut result,
        &mut product,
    )?;
    Ok(result)
}

/// The same merge, reusing the caller's term storage and shifted row.
#[allow(clippy::too_many_arguments)]
pub(crate) fn combine_into<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    s: Option<&R::Value>,
    left: &[u32],
    mut coefficients: impl MergeCoefficients<R>,
    start: usize,
    cancels: bool,
    t: &R::Value,
    monomial: &[u32],
    g: &Sparse<R::Value>,
    result: &mut Sparse<R::Value>,
    product: &mut [u32],
) -> Result<(), PolynomialError> {
    let width = g.width;
    let left = LeftRows {
        exponents: left,
        width,
    };
    result.exponents.clear();
    result.coefficients.clear();
    let capacity = left.len() + g.len();
    result.exponents.reserve(capacity * width);
    result.coefficients.reserve(capacity);
    append_left(ring, s, &left, &mut coefficients, 0..start, result)?;
    let (mut i, mut j) = if cancels { (start + 1, 1) } else { (start, 0) };
    if j == g.len() {
        return append_left(ring, s, &left, &mut coefficients, i..left.len(), result);
    }
    // Apply the minus sign to the multiplier once, not to each product.
    let negative = ring.negate(t);
    product_into(monomial, g.row(j), product)?;
    while i < left.len() && j < g.len() {
        match compare(order, left.row(i), product) {
            Ordering::Greater => {
                // The left terms between two consecutive shifted right
                // terms can be copied as a block. Probe a short distance
                // first to keep an interleaved merge linear.
                let mut end = i + 1;
                if let Some(probe) = i.checked_add(8).filter(|&probe| probe < left.len())
                    && compare(order, left.row(probe), product) == Ordering::Greater
                {
                    end = left_run_end(order, &left, probe, product);
                }
                append_left(ring, s, &left, &mut coefficients, i..end, result)?;
                i = end;
            }
            Ordering::Less => {
                let coefficient = ring.scale(Some(&negative), &g.coefficients[j])?;
                result.push(product, coefficient);
                j += 1;
                if j < g.len() {
                    product_into(monomial, g.row(j), product)?;
                }
            }
            Ordering::Equal => {
                let coefficient = coefficients.sum(ring, s, i, &negative, &g.coefficients[j])?;
                if !ring.is_zero(&coefficient) {
                    result.push(product, coefficient);
                }
                i += 1;
                j += 1;
                if j < g.len() {
                    product_into(monomial, g.row(j), product)?;
                }
            }
        }
    }
    append_left(ring, s, &left, &mut coefficients, i..left.len(), result)?;
    if j < g.len() {
        result.push(product, ring.scale(Some(&negative), &g.coefficients[j])?);
        for index in (j + 1)..g.len() {
            product_into(monomial, g.row(index), product)?;
            result.push(
                product,
                ring.scale(Some(&negative), &g.coefficients[index])?,
            );
        }
    }
    Ok(())
}

fn left_run_end(order: MonomialOrder, left: &LeftRows<'_>, start: usize, key: &[u32]) -> usize {
    let mut low = start + 1;
    let mut high = left.len();
    let mut stride = 16;
    while let Some(probe) = start.checked_add(stride).filter(|&probe| probe < high) {
        if compare(order, left.row(probe), key) != Ordering::Greater {
            high = probe;
            break;
        }
        low = probe + 1;
        stride = stride.saturating_mul(2);
    }
    while low < high {
        let mid = low + (high - low) / 2;
        if compare(order, left.row(mid), key) == Ordering::Greater {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    low
}

struct LeftRows<'a> {
    exponents: &'a [u32],
    width: usize,
}

impl LeftRows<'_> {
    fn len(&self) -> usize {
        self.exponents.len() / self.width
    }

    fn row(&self, index: usize) -> &[u32] {
        &self.exponents[index * self.width..][..self.width]
    }
}

pub(crate) trait MergeCoefficients<R: Coefficients> {
    fn sum(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        index: usize,
        multiplier: &R::Value,
        other: &R::Value,
    ) -> Result<R::Value, PolynomialError>;
    fn append(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        indices: std::ops::Range<usize>,
        output: &mut Vec<R::Value>,
    ) -> Result<(), PolynomialError>;
}

impl<R: Coefficients> MergeCoefficients<R> for &[R::Value] {
    fn sum(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        index: usize,
        multiplier: &R::Value,
        other: &R::Value,
    ) -> Result<R::Value, PolynomialError> {
        ring.scaled_sum(scale, &self[index], multiplier, other)
    }
    fn append(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        indices: std::ops::Range<usize>,
        output: &mut Vec<R::Value>,
    ) -> Result<(), PolynomialError> {
        let coefficients = &self[indices];
        if scale.is_some() {
            for coefficient in coefficients {
                output.push(ring.scale(scale, coefficient)?);
            }
        } else {
            output.extend_from_slice(coefficients);
        }
        Ok(())
    }
}

impl<R: Coefficients> MergeCoefficients<R> for &mut [R::Value] {
    fn sum(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        index: usize,
        multiplier: &R::Value,
        other: &R::Value,
    ) -> Result<R::Value, PolynomialError> {
        ring.scaled_sum_owned(scale, &mut self[index], multiplier, other)
    }
    fn append(
        &mut self,
        ring: &R,
        scale: Option<&R::Value>,
        indices: std::ops::Range<usize>,
        output: &mut Vec<R::Value>,
    ) -> Result<(), PolynomialError> {
        for coefficient in &mut self[indices] {
            output.push(ring.scale_owned(scale, coefficient)?);
        }
        Ok(())
    }
}

/// A contiguous run from the left input never needs per-term monomial work.
fn append_left<R: Coefficients>(
    ring: &R,
    scale: Option<&R::Value>,
    left: &LeftRows<'_>,
    coefficients: &mut impl MergeCoefficients<R>,
    indices: std::ops::Range<usize>,
    output: &mut Sparse<R::Value>,
) -> Result<(), PolynomialError> {
    output
        .exponents
        .extend_from_slice(&left.exponents[indices.start * left.width..indices.end * left.width]);
    coefficients.append(ring, scale, indices, &mut output.coefficients)
}

/// `p` with every coefficient multiplied by `factor`.
pub(crate) fn scaled<R: Coefficients>(
    ring: &R,
    p: &Sparse<R::Value>,
    factor: &R::Value,
) -> Result<Sparse<R::Value>, PolynomialError> {
    let mut result = p.clone();
    let mut index = 0;
    while index < result.coefficients.len() {
        result.coefficients[index] = ring.scale(Some(factor), &p.coefficients[index])?;
        index += 1;
    }
    Ok(result)
}
