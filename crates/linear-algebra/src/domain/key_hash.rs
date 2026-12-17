//! A deterministic hasher for the sparse accumulator's maps, keyed by
//! packed monomials: a key is already a unique integer, so one multiply
//! spreads it (the standard library's default hasher cost more than the
//! lookups it served, 2026-12-17). The high half is folded into the low
//! bits, which the map uses for its buckets: keys differing only in their
//! leading variables' digits would otherwise share them.

use std::hash::{BuildHasher, Hasher};

/// Builds [`KeyHash`]es.
#[derive(Clone, Copy, Default)]
pub(crate) struct KeyHasher;

impl BuildHasher for KeyHasher {
    type Hasher = KeyHash;

    fn build_hasher(&self) -> KeyHash {
        KeyHash(0)
    }
}

/// Multiplicative hashing of the written words.
pub(crate) struct KeyHash(u64);

const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

impl Hasher for KeyHash {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(26) ^ value).wrapping_mul(MULTIPLIER);
    }

    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 32)
    }
}
