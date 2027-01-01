//! 128 bits of SHA-256, over parts with their lengths. A verdict's file name
//! needs no more than a good hash, as the file holds the whole text it was
//! checked for and a hit is compared with it; but the identity of a project
//! stands for the contents of its files, which nothing compares.

use verin_execution::Sha256;

pub(crate) struct Hasher(Sha256);

impl Hasher {
    pub(crate) fn new() -> Hasher {
        Hasher(Sha256::new())
    }

    /// Adds `bytes` and their length (so concatenations differ).
    pub(crate) fn bytes(&mut self, bytes: &[u8]) {
        self.0.update(&(bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }

    pub(crate) fn text(&mut self, text: &str) {
        self.bytes(text.as_bytes());
    }

    pub(crate) fn finish(self) -> u128 {
        self.0.finish_u128()
    }
}

/// The hash of `text` as 32 hexadecimal digits.
pub(crate) fn hex(value: u128) -> String {
    format!("{value:032x}")
}
