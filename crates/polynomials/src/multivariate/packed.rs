//! Exponent vectors packed into one `u64`, the first variable in the
//! highest bits, so integer order is lexicographic order and adding keys
//! multiplies monomials. A product's keys are packed with widths that hold
//! every exponent of the product, so no field carries into the next.

use super::Monomial;

/// Packing is used for at most this many variables (the widths live on
/// the stack).
pub(crate) const MAX_PACKED_VARIABLES: usize = 16;

/// Bits per variable.
pub(crate) struct Packing {
    widths: [u32; MAX_PACKED_VARIABLES],
    count: usize,
}

impl Packing {
    /// Widths holding the exponents of a product of a term of `left` and a
    /// term of `right`, if there are few enough variables and they fit in
    /// 64 bits together.
    pub(crate) fn for_product<C>(
        left: &[(Monomial, C)],
        right: &[(Monomial, C)],
        variable_count: usize,
    ) -> Option<Packing> {
        if variable_count > MAX_PACKED_VARIABLES {
            return None;
        }
        let mut bounds = [0u64; MAX_PACKED_VARIABLES];
        raise_bounds(&mut bounds, left);
        raise_bounds(&mut bounds, right);
        let mut widths = [0u32; MAX_PACKED_VARIABLES];
        let mut total = 0;
        let mut variable = 0;
        while variable < variable_count {
            // An exponent must also fit in `u32` when unpacked.
            if bounds[variable] > u64::from(u32::MAX) {
                return None;
            }
            widths[variable] = 64 - bounds[variable].leading_zeros();
            total += widths[variable];
            variable += 1;
        }
        if total > 64 {
            return None;
        }
        Some(Packing {
            widths,
            count: variable_count,
        })
    }

    /// The widest proper suffix made of whole fields that fits `limit`.
    pub(crate) fn suffix_bits(&self, limit: u32) -> u32 {
        let mut suffix = 0;
        for &width in self.widths[..self.count].iter().skip(1).rev() {
            if suffix + width > limit {
                break;
            }
            suffix += width;
        }
        suffix
    }

    /// The key of `monomial` (every exponent fits its width).
    pub(crate) fn pack(&self, monomial: &Monomial) -> u64 {
        let exponents = monomial.exponents();
        let mut key = 0u64;
        let mut index = 0;
        while index < self.count {
            key = match self.widths[index] {
                0 => key,
                64 => u64::from(exponents[index]),
                width => (key << width) | u64::from(exponents[index]),
            };
            index += 1;
        }
        key
    }

    /// The monomial of `key`.
    pub(crate) fn unpack(&self, key: u64) -> Monomial {
        let mut exponents = [0u32; MAX_PACKED_VARIABLES];
        let mut rest = key;
        let mut index = self.count;
        while index > 0 {
            index -= 1;
            let width = self.widths[index];
            if width == 64 {
                exponents[index] = rest as u32;
                rest = 0;
            } else if width > 0 {
                exponents[index] = (rest & ((1u64 << width) - 1)) as u32;
                rest >>= width;
            }
        }
        Monomial::from_slice(&exponents[..self.count])
    }
}

/// Adds the largest exponent of each variable among `terms` to `bounds`'
/// running maximum, per side: `bounds` ends as the sum of both sides'
/// maxima when called once per side.
fn raise_bounds<C>(bounds: &mut [u64; MAX_PACKED_VARIABLES], terms: &[(Monomial, C)]) {
    let mut side = [0u32; MAX_PACKED_VARIABLES];
    let mut index = 0;
    while index < terms.len() {
        raise(&mut side, terms[index].0.exponents());
        index += 1;
    }
    let mut variable = 0;
    while variable < MAX_PACKED_VARIABLES {
        bounds[variable] += u64::from(side[variable]);
        variable += 1;
    }
}

fn raise(side: &mut [u32; MAX_PACKED_VARIABLES], exponents: &[u32]) {
    let mut variable = 0;
    while variable < exponents.len() {
        if exponents[variable] > side[variable] {
            side[variable] = exponents[variable];
        }
        variable += 1;
    }
}
