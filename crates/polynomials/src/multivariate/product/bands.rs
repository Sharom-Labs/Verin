//! Accumulate a bounded suffix of the packed exponents at a time. Distinct
//! sums of prefixes own disjoint output bands, so there is no partial-product
//! heap and no intermediate coefficient normalization.

use std::collections::BTreeMap;

use verin_arithmetic::Integer;
use verin_execution::{Run, map_in_order};

use super::{Monomial, PRODUCTS_PER_CHECK, Packing, PolynomialError};

const MAX_SUFFIX_BITS: u32 = 21;
const MIN_PRODUCTS: usize = 1 << 17;
const MAX_GROUP_PAIRS: usize = 1 << 17;
const BANDS_PER_JOB: usize = 12;

type Term = (usize, i64);
struct Input {
    terms: Vec<Term>,
    groups: Vec<(u64, std::ops::Range<usize>)>,
    bits: u32,
}

fn input(
    terms: &[(Monomial, Integer)],
    keys: &[u64],
    shift: u32,
    run: &Run,
) -> Result<Option<Input>, PolynomialError> {
    let mut data = Vec::with_capacity(terms.len());
    let mut groups = Vec::new();
    let mut bits = 0;
    let mask = (1 << shift) - 1;
    let mut prefix = keys[0] >> shift;
    let mut start = 0;
    for (index, ((_, coefficient), &key)) in terms.iter().zip(keys).enumerate() {
        if index.is_multiple_of(PRODUCTS_PER_CHECK) {
            run.check()?;
        }
        if key >> shift != prefix {
            groups.push((prefix, start..index));
            prefix = key >> shift;
            start = index;
        }
        let Some(coefficient) = coefficient.to_i64() else {
            return Ok(None);
        };
        bits = bits.max(u64::BITS - coefficient.unsigned_abs().leading_zeros());
        data.push(((key & mask) as usize, coefficient));
    }
    groups.push((prefix, start..terms.len()));
    Ok(Some(Input {
        terms: data,
        groups,
        bits,
    }))
}

type Band = (u64, Vec<(usize, usize)>);

pub(super) fn multiply(
    left: &[(Monomial, Integer)],
    right: &[(Monomial, Integer)],
    left_keys: &[u64],
    right_keys: &[u64],
    packing: &Packing,
    run: &Run,
) -> Result<Option<Terms>, PolynomialError> {
    let products = left.len().saturating_mul(right.len());
    if products < MIN_PRODUCTS {
        return Ok(None);
    }
    let shift = packing.suffix_bits(MAX_SUFFIX_BITS);
    if shift == 0 || (1usize << shift) > products / 2 {
        return Ok(None);
    }
    let Some(left) = input(left, left_keys, shift, run)? else {
        return Ok(None);
    };
    let Some(right) = input(right, right_keys, shift, run)? else {
        return Ok(None);
    };
    // Each nonzero destination can contain at most one product for each
    // term of the smaller input, irrespective of the product signs.
    let terms = left.terms.len().min(right.terms.len());
    let bits = left.bits + right.bits + (usize::BITS - (terms - 1).leading_zeros());
    if bits <= 127 {
        accumulate::<i128>(&left, &right, packing, products, shift, run)
    } else {
        accumulate::<Wide>(&left, &right, packing, products, shift, run)
    }
}

trait Accumulator: Copy + Default + Send {
    fn add_product(&mut self, a: i64, b: i64);
    fn finish(self) -> Integer;
}

impl Accumulator for i128 {
    #[inline]
    fn add_product(&mut self, a: i64, b: i64) {
        *self += i128::from(a) * i128::from(b);
    }

    #[inline]
    fn finish(self) -> Integer {
        Integer::from_i128(self)
    }
}

// At most usize::MAX products, each bounded by 2^126 in magnitude, so
// a signed 192-bit sum suffices even when all partial sums have one sign.
#[derive(Clone, Copy, Default)]
struct Wide([u64; 3]);

impl Accumulator for Wide {
    #[inline]
    fn add_product(&mut self, a: i64, b: i64) {
        let product = i128::from(a) * i128::from(b);
        let bottom = (u128::from(self.0[1]) << 64) | u128::from(self.0[0]);
        let (sum, carry) = bottom.overflowing_add(product as u128);
        self.0[0] = sum as u64;
        self.0[1] = (sum >> 64) as u64;
        self.0[2] = self.0[2]
            .wrapping_add(u64::from(carry))
            .wrapping_sub(u64::from(product < 0));
    }

    fn finish(self) -> Integer {
        let [lo, hi, upper] = self.0;
        let lower = ((u128::from(hi) << 64) | u128::from(lo)) as i128;
        if upper == (lower >> 127) as u64 {
            return Integer::from_i128(lower);
        }
        let negative = (upper as i64) < 0;
        let magnitude = if negative {
            let (lo, carry) = (!lo).overflowing_add(1);
            let (hi, carry) = (!hi).overflowing_add(u64::from(carry));
            vec![lo, hi, (!upper).wrapping_add(u64::from(carry))]
        } else {
            vec![lo, hi, upper]
        };
        Integer::from_sign_and_limbs(negative, magnitude)
    }
}

type Terms = Vec<(Monomial, Integer)>;

fn accumulate<S: Accumulator>(
    left: &Input,
    right: &Input,
    packing: &Packing,
    products: usize,
    shift: u32,
    run: &Run,
) -> Result<Option<Terms>, PolynomialError> {
    let group_pairs = left.groups.len().saturating_mul(right.groups.len());
    if group_pairs > MAX_GROUP_PAIRS || group_pairs > products / 32 {
        return Ok(None);
    }
    let slots = 1usize << shift;
    let bytes_per_job = (slots * size_of::<S>() + slots.div_ceil(64) * size_of::<u64>()) as u64;
    let bytes = bytes_per_job.saturating_mul(run.threads() as u64);
    let limits = run.limits();
    if limits.memory_limit.is_some_and(|limit| bytes > limit / 4)
        || limits
            .memory_limit_engine
            .is_some_and(|limit| bytes > limit.saturating_sub(run.engine_memory().current()) / 4)
    {
        return Ok(None);
    }
    // The split is between exponent fields. Packing sizes each field for
    // the product, so adding suffixes never carries into the prefix.
    let mut bands = BTreeMap::<_, Vec<_>>::new();
    for (i, (l, _)) in left.groups.iter().enumerate() {
        run.check()?;
        for (j, (r, _)) in right.groups.iter().enumerate() {
            if j != 0 && j.is_multiple_of(PRODUCTS_PER_CHECK) {
                run.check()?;
            }
            bands.entry(l + r).or_default().push((i, j));
        }
    }
    let bands: Vec<Band> = bands.into_iter().rev().collect();
    let jobs: Vec<_> = bands.chunks(BANDS_PER_JOB).collect();
    let parts = map_in_order(run, &jobs, |_, bands| {
        run.engine_memory().allocate(bytes_per_job);
        let _account = super::accumulate::Account(run.engine_memory(), bytes_per_job);
        run.check()?;
        let mut sums = vec![S::default(); slots];
        let mut seen = vec![0u64; slots.div_ceil(64)];
        let mut part = Vec::new();
        for (prefix, pairs) in *bands {
            run.check()?;
            for &(i, j) in pairs {
                let l = &left.terms[left.groups[i].1.clone()];
                let r = &right.terms[right.groups[j].1.clone()];
                for &(a_slot, a) in l {
                    for r in r.chunks(PRODUCTS_PER_CHECK) {
                        run.check()?;
                        for &(b_slot, b) in r {
                            let slot = a_slot + b_slot;
                            sums[slot].add_product(a, b);
                            seen[slot / 64] |= 1 << (slot % 64);
                        }
                    }
                }
            }
            for (block, bits) in seen.iter_mut().enumerate().rev() {
                if block.is_multiple_of(PRODUCTS_PER_CHECK / 64) {
                    run.check()?;
                }
                let mut dirty = std::mem::take(bits);
                while dirty != 0 {
                    let bit = 63 - dirty.leading_zeros();
                    dirty ^= 1 << bit;
                    let slot = block * 64 + bit as usize;
                    let sum = std::mem::take(&mut sums[slot]).finish();
                    if !sum.is_zero() {
                        part.push((packing.unpack((prefix << shift) | slot as u64), sum));
                    }
                }
            }
        }
        Ok::<_, PolynomialError>(part)
    })?;
    if parts.len() == 1 {
        return Ok(parts.into_iter().next());
    }
    let mut terms = Vec::with_capacity(parts.iter().map(Vec::len).sum());
    for mut part in parts {
        terms.append(&mut part);
    }
    Ok(Some(terms))
}
