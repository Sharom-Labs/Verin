//! Maps and sets keyed by handles, with a deterministic one-multiply hash:
//! a handle is already a unique integer, and the standard library's default
//! hasher costs more than the lookup it serves on large expressions.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};

use cedar_kernel::Expr;

#[derive(Clone, Copy, Default)]
pub(crate) struct HandleHasher;

impl BuildHasher for HandleHasher {
    type Hasher = HandleHash;

    fn build_hasher(&self) -> HandleHash {
        HandleHash(0)
    }
}

/// Fibonacci-style multiplicative hashing of the written words.
pub(crate) struct HandleHash(u64);

const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;

impl Hasher for HandleHash {
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.write_u64(u64::from(value));
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(26) ^ value).wrapping_mul(MULTIPLIER);
    }

    fn finish(&self) -> u64 {
        self.0
    }
}

pub(crate) type HandleMap<V> = HashMap<Expr, V, HandleHasher>;
pub(crate) type HandleSet = HashSet<Expr, HandleHasher>;
