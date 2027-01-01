//! The stable content hash.
//!
//! Definition: a 128-bit state taken over a canonical serialization into
//! 64-bit words (each step: `state = swap((state ^ word) * MULTIPLIER)`,
//! where `swap` exchanges the halves), followed by a fixed bijective
//! finalizer that mixes the high half into the low half.
//!
//! The multiplier is odd, so the low half of a product determines the low
//! half of the state that gave it, and after the swap the next word cannot
//! reach it: from one state, two different pairs of words never lead to one
//! state. (Without the swap, and with a sparse multiplier as in FNV-1a, a
//! second word can undo the first: pairs of two-word integers then share a
//! hash.) Every node's serialization starts with a tag word and
//! contains its children's content hashes (two words each, low half first),
//! so a node's hash depends only on its structure: never on handles,
//! creation order, the workspace, or the process. Small fields (tags, flags,
//! marks, `u32`s) take one word each; text is its UTF-8 length followed by
//! its bytes packed little-endian, eight per word, the last word padded with
//! zeros.
//!
//! Different expressions can still have one content hash, and who looks for
//! such a pair can find it: the hash is not cryptographic. It only says where to look:
//! whoever finds something by it compares the contents. What has no contents
//! to compare has a [`ContentDigest`] instead.
//!
//! Changing anything here changes every cache key: bump the cache format.

use verin_arithmetic::Integer;
use verin_execution::Sha256;

use crate::store::SymbolKey;
use crate::{Decorations, Settings};

/// Whether this build has content hashes of six bits (the feature
/// `short-hashes`), under which almost everything collides. For tests: no
/// result may change.
#[doc(hidden)]
pub const SHORT_HASHES: bool = cfg!(feature = "short-hashes");

const OFFSET_BASIS: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
const MULTIPLIER: u128 = 0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645;

/// Node tags. Append-only.
pub(crate) mod tag {
    pub(crate) const SMALL_INTEGER: u8 = 1;
    pub(crate) const BIG_INTEGER: u8 = 2;
    pub(crate) const RATIONAL: u8 = 3;
    pub(crate) const SYMBOL: u8 = 4;
    pub(crate) const FUNCTION: u8 = 5;
    pub(crate) const SLOT: u8 = 6;
    pub(crate) const LAMBDA: u8 = 7;
    pub(crate) const CALL: u8 = 8;
    pub(crate) const APPLY: u8 = 9;
    pub(crate) const GUARDED: u8 = 10;
    pub(crate) const PENDING: u8 = 11;
    pub(crate) const NAMED_SYMBOL: u8 = 12;
    pub(crate) const FRESH_SYMBOL: u8 = 13;
    pub(crate) const FUNCTION_NAME: u8 = 14;
    pub(crate) const INVOCATION: u8 = 15;
    pub(crate) const PENDING_SPEC: u8 = 16;
    pub(crate) const INTEGER: u8 = 17;
    pub(crate) const CACHE_KEY: u8 = 18;
    pub(crate) const REGISTRY: u8 = 19;
    pub(crate) const OPERATOR: u8 = 20;
    pub(crate) const APART: u8 = 21;
    pub(crate) const EXPRESSION: u8 = 22;
}

/// Value tags, for invocation and pending keys. Append-only.
pub(crate) mod value_tag {
    pub(crate) const EXPR: u8 = 0;
    pub(crate) const BOOL: u8 = 1;
    pub(crate) const TRUTH: u8 = 2;
    pub(crate) const INTEGER: u8 = 3;
    pub(crate) const TEXT: u8 = 4;
    pub(crate) const LIST: u8 = 5;
    pub(crate) const CERTIFICATE: u8 = 6;
    pub(crate) const NOTHING: u8 = 7;
}

/// The canonical serialization, word by word: one definition for the content
/// hash and for the digest that identities rest on.
pub(crate) trait Words {
    fn u64(&mut self, word: u64);

    fn byte(&mut self, byte: u8) {
        self.u64(u64::from(byte));
    }

    fn u32(&mut self, value: u32) {
        self.u64(u64::from(value));
    }

    fn u128(&mut self, value: u128) {
        self.u64(value as u64);
        self.u64((value >> 64) as u64);
    }

    fn length(&mut self, length: usize) {
        self.u64(length as u64);
    }

    fn text(&mut self, text: &str) {
        self.length(text.len());
        for chunk in text.as_bytes().chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.u64(u64::from_le_bytes(word));
        }
    }

    fn optional_text(&mut self, text: &Option<String>) {
        match text {
            None => self.byte(0),
            Some(text) => {
                self.byte(1);
                self.text(text);
            }
        }
    }

    /// Values that fit in an `i64` serialize as that `i64`; others as sign,
    /// limb count, and the normalized magnitude limbs. Equal values
    /// serialize identically.
    fn integer(&mut self, value: &Integer) {
        match value.to_i64() {
            Some(v) => {
                self.byte(tag::SMALL_INTEGER);
                self.u64(v as u64);
            }
            None => {
                let limbs = value.magnitude_limbs();
                self.byte(tag::BIG_INTEGER);
                self.byte(u8::from(value.is_negative()));
                self.length(limbs.len());
                for limb in limbs.iter() {
                    self.u64(*limb);
                }
            }
        }
    }

    fn decorations(&mut self, decorations: &Decorations) {
        self.length(decorations.over.len());
        for mark in &decorations.over {
            self.byte(*mark as u8);
        }
        self.length(decorations.under.len());
        for mark in &decorations.under {
            self.byte(*mark as u8);
        }
        self.optional_text(&decorations.left_superscript);
        self.optional_text(&decorations.left_subscript);
        self.byte(decorations.primes);
    }

    /// Hashes the settings that can change a result (see
    /// `Settings::result_key`). Limits, threads, and recording never change a
    /// result, so values differing only in those share one identity.
    fn result_settings(&mut self, settings: &Settings) {
        let (precision_bits, rounding) = settings.result_key();
        self.u32(precision_bits);
        self.byte(rounding as u8);
    }
}

pub(crate) struct ContentHasher(u128);

impl Words for ContentHasher {
    #[inline]
    fn u64(&mut self, word: u64) {
        self.0 = (self.0 ^ u128::from(word))
            .wrapping_mul(MULTIPLIER)
            .rotate_left(64);
    }
}

impl ContentHasher {
    pub(crate) fn new(tag: u8) -> ContentHasher {
        let mut hasher = ContentHasher(OFFSET_BASIS);
        hasher.byte(tag);
        hasher
    }

    /// Continues from a state saved with [`state`](Self::state).
    pub(crate) fn resume(state: u128) -> ContentHasher {
        ContentHasher(state)
    }

    /// The state so far (not a hash: see [`finish`](Self::finish)), for
    /// serializations that share a prefix.
    pub(crate) fn state(&self) -> u128 {
        self.0
    }

    pub(crate) fn finish(self) -> u128 {
        let high = (self.0 >> 64) as u64;
        let low = self.0 as u64;
        let low = mix64(low ^ high.rotate_left(32));
        let high = mix64(high ^ low);
        let hash = (u128::from(high) << 64) | u128::from(low);
        if SHORT_HASHES { hash & 0x3f } else { hash }
    }
}

/// The same serialization under SHA-256: for what is equal exactly when its
/// digest is, because the contents are not there to compare.
///
/// SHA-256 costs the same for every byte, so words are written short: seven
/// bits to a byte, lowest first, with the high bit set on all but the last.
/// Each form shows where it ends, so different serializations stay different.
pub(crate) struct ContentDigest(Sha256);

impl Words for ContentDigest {
    fn u64(&mut self, mut word: u64) {
        let mut bytes = [0u8; 10];
        let mut length = 0;
        while word >= 0x80 {
            bytes[length] = word as u8 | 0x80;
            word >>= 7;
            length += 1;
        }
        bytes[length] = word as u8;
        self.0.update(&bytes[..=length]);
    }

    fn byte(&mut self, byte: u8) {
        self.0.update(&[byte]);
    }

    fn u128(&mut self, value: u128) {
        self.0.update(&value.to_le_bytes());
    }

    fn text(&mut self, text: &str) {
        self.length(text.len());
        self.0.update(text.as_bytes());
    }
}

impl ContentDigest {
    pub(crate) fn new(tag: u8) -> ContentDigest {
        let mut digest = ContentDigest(Sha256::new());
        digest.byte(tag);
        digest
    }

    pub(crate) fn finish(self) -> u128 {
        self.0.finish_u128()
    }
}

/// MurmurHash3's 64-bit finalizer (a bijection).
pub(crate) const fn mix64(mut k: u64) -> u64 {
    k ^= k >> 33;
    k = k.wrapping_mul(0xff51_afd7_ed55_8ccd);
    k ^= k >> 33;
    k = k.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    k ^= k >> 33;
    k
}

/// The hasher state after the start of a call's serialization: its tag and
/// its function's identity hash (see `Ctx::call_hash`).
pub(crate) fn call_prefix(function_hash: u128) -> u128 {
    let mut hasher = ContentHasher::new(tag::CALL);
    hasher.u128(function_hash);
    hasher.state()
}

/// A function's identity hash: its name and decorations.
pub(crate) fn function_hash(name: &str, decorations: &Decorations) -> u128 {
    let mut hasher = ContentHasher::new(tag::FUNCTION_NAME);
    hasher.text(name);
    hasher.decorations(decorations);
    hasher.finish()
}

/// A symbol's identity hash: its key and the content hash of its domain.
pub(crate) fn symbol_hash(key: &SymbolKey, domain: Option<u128>) -> u128 {
    let mut hasher = match key {
        SymbolKey::Named { name, decorations } => {
            let mut hasher = ContentHasher::new(tag::NAMED_SYMBOL);
            hasher.text(name);
            hasher.decorations(decorations);
            hasher
        }
        SymbolKey::Fresh {
            invocation,
            local_index,
            decorations,
        } => {
            let mut hasher = ContentHasher::new(tag::FRESH_SYMBOL);
            hasher.u128(*invocation);
            hasher.u32(*local_index);
            hasher.decorations(decorations);
            hasher
        }
    };
    match domain {
        None => hasher.byte(0),
        Some(domain) => {
            hasher.byte(1);
            hasher.u128(domain);
        }
    }
    hasher.finish()
}
