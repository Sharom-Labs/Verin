//! A 128-bit hash over bytes, for the names of entry files and for
//! checksums. Neither decides what a file is the answer to.
//!
//! FNV-1a with 128-bit parameters over 64-bit little-endian words (the
//! last word zero-padded, then the byte length), followed by MurmurHash3's
//! 64-bit finalizer on each half. Not cryptographic: it detects damage
//! (torn writes, bit rot, truncation), it does not resist tampering, and a
//! hit is also checked against the call's arguments.

const OFFSET_BASIS: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;

pub(crate) struct Hasher(u128);

impl Hasher {
    pub(crate) fn new() -> Hasher {
        Hasher(OFFSET_BASIS)
    }

    pub(crate) fn word(&mut self, word: u64) {
        self.0 ^= u128::from(word);
        self.0 = self.0.wrapping_mul(PRIME);
    }

    pub(crate) fn u128(&mut self, value: u128) {
        self.word(value as u64);
        self.word((value >> 64) as u64);
    }

    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        let (words, rest) = bytes.as_chunks::<8>();
        for word in words {
            self.word(u64::from_le_bytes(*word));
        }
        if !rest.is_empty() {
            let mut word = [0u8; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.word(u64::from_le_bytes(word));
        }
        self.word(bytes.len() as u64);
    }

    pub(crate) fn finish(self) -> u128 {
        let high = mix64((self.0 >> 64) as u64);
        let low = mix64(self.0 as u64 ^ high);
        (u128::from(high) << 64) | u128::from(low)
    }
}

fn mix64(mut k: u64) -> u64 {
    k ^= k >> 33;
    k = k.wrapping_mul(0xff51_afd7_ed55_8ccd);
    k ^= k >> 33;
    k = k.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    k ^= k >> 33;
    k
}

/// The checksum of `bytes`.
#[doc(hidden)]
pub fn checksum(bytes: &[u8]) -> u128 {
    let mut hasher = Hasher::new();
    hasher.bytes(bytes);
    hasher.finish()
}
