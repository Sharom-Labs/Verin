//! A 128-bit FNV-1a hash, for cache file names. Not relied on for
//! correctness: an entry stores the whole text it was checked for, and a
//! hit is compared with it, so a collision is a miss.

const OFFSET_BASIS: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

pub(crate) struct Hasher(u128);

impl Hasher {
    pub(crate) fn new() -> Hasher {
        Hasher(OFFSET_BASIS)
    }

    /// Adds `bytes` and their length (so concatenations differ).
    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u128::from(byte);
            self.0 = self.0.wrapping_mul(PRIME);
        }
        for byte in (bytes.len() as u64).to_le_bytes() {
            self.0 ^= u128::from(byte);
            self.0 = self.0.wrapping_mul(PRIME);
        }
    }

    pub(crate) fn text(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }

    pub(crate) fn finish(&self) -> u128 {
        self.0
    }
}

/// The hash of `text` as 32 hexadecimal digits.
pub(crate) fn hex(value: u128) -> String {
    format!("{value:032x}")
}
