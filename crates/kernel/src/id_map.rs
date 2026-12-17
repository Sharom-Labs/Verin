//! Maps and sets keyed by identifiers Cedar assigns (handles, symbol and
//! function identifiers, indices, exponent vectors), with a fixed-seed
//! multiplicative hash.
//!
//! The standard library's default hasher is SipHash with a random seed per
//! process: it defends tables keyed by untrusted input against collision
//! flooding, but costs more than the lookups these tables serve, and its
//! per-process seed makes instruction counts differ from run to run. Keys
//! here are already unique integers that callers cannot choose, so one
//! multiply per word spreads them. Tables keyed by text or other content a
//! user supplies (symbol names, parsed strings, polynomial coefficients)
//! keep the standard library's hasher.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

/// A map keyed by Cedar-assigned identifiers.
pub type IdMap<K, V> = HashMap<K, V, IdHasher>;

/// A set of Cedar-assigned identifiers.
pub type IdSet<T> = HashSet<T, IdHasher>;

/// Builds [`IdHash`]es; the same seed in every process.
#[derive(Clone, Copy, Debug, Default)]
pub struct IdHasher;

impl BuildHasher for IdHasher {
    type Hasher = IdHash;

    #[inline]
    fn build_hasher(&self) -> IdHash {
        IdHash(0)
    }
}

/// Fibonacci-style multiplicative hashing of the written words. The table
/// takes its buckets from the low bits, which for a one-word key depend
/// only on the key's low bits: right for handles and indices, whose low
/// bits are what varies. Keys that may differ only in their high bits need
/// their halves folded together first (linear algebra's packed monomials
/// have their own hasher for that; folding here would cost every handle
/// lookup two instructions, 2% on whole traversals).
#[derive(Clone, Copy, Debug)]
pub struct IdHash(u64);

const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

impl Hasher for IdHash {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for word in words {
            self.write_u64(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            let mut word = [0; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(26) ^ value).wrapping_mul(MULTIPLIER);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        self.write_u64(value as u64);
        self.write_u64((value >> 64) as u64);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}
