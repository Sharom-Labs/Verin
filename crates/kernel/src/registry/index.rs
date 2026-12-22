//! The registry's lookup tables: an open-addressing index from 64-bit hashes
//! to dense positions, and the hashes it is keyed by.
//!
//! The index stores only a hash and a position per entry; the entries
//! themselves (names, descriptors) stay in the tables that own them, and a
//! lookup confirms a hash match by comparing the entry itself, so two keys
//! with the same hash are both kept and found. Hashes are deterministic (no
//! per-process seed): the keys are Verin's own names, never untrusted input.

use crate::hash::mix64;

/// Never a position: marks a free slot.
const EMPTY: u32 = u32::MAX;

/// The smallest table allocated, in slots (half a kilobyte): enough for
/// small registries without growing.
const MINIMUM_SLOTS: usize = 64;

/// Eight bytes: the high half of the entry's hash (its tag) and its
/// position. The tag chooses where probing starts, so growing needs nothing
/// else, and comparing tags rules out nearly every non-matching entry
/// without touching it.
#[derive(Clone, Copy)]
pub(super) struct Slot {
    tag: u32,
    position: u32,
}

pub(super) const FREE: Slot = Slot {
    tag: 0,
    position: EMPTY,
};

fn tag(hash: u64) -> u32 {
    (hash >> 32) as u32
}

/// At most half full, so every probe sequence reaches a free slot.
#[derive(Default)]
pub(crate) struct HashIndex {
    slots: Vec<Slot>,
    len: usize,
}

impl HashIndex {
    /// The position of the entry with this hash for which `matches` holds.
    #[inline]
    pub(crate) fn find(&self, hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
        find(&self.slots, hash, matches)
    }

    /// Adds an entry. The caller has checked, with [`find`](Self::find),
    /// that no entry with the same key is present.
    pub(crate) fn insert(&mut self, hash: u64, position: u32) {
        if 2 * (self.len + 1) > self.slots.len() {
            let mut grown = vec![FREE; slot_count(self.len + 1)];
            for slot in &self.slots {
                if slot.position != EMPTY {
                    place(&mut grown, *slot);
                }
            }
            self.slots = grown;
        }
        place(&mut self.slots, Slot::new(hash, position));
        self.len += 1;
    }
}

impl Slot {
    pub(super) fn new(hash: u64, position: u32) -> Self {
        Self {
            tag: tag(hash),
            position,
        }
    }
}

/// Probes an index without allocating. A tag hit still compares names.
#[inline]
pub(super) fn find(slots: &[Slot], hash: u64, matches: impl Fn(u32) -> bool) -> Option<u32> {
    let mask = slots.len().wrapping_sub(1);
    let tag = tag(hash);
    let mut probe = tag as usize;
    let mut found = None;
    let mut searching = !slots.is_empty();
    while searching {
        let slot = slots[probe & mask];
        if slot.position == EMPTY {
            searching = false;
        } else if slot.tag == tag && matches(slot.position) {
            found = Some(slot.position);
            searching = false;
        }
        probe = probe.wrapping_add(1);
    }
    found
}

/// Room for `entries` at most half full: a power of two.
pub(super) fn slot_count(entries: usize) -> usize {
    (2 * entries).next_power_of_two().max(MINIMUM_SLOTS)
}

/// Puts `slot` in the first free slot of its probe sequence.
pub(super) fn place(slots: &mut [Slot], slot: Slot) {
    let mask = slots.len() - 1;
    let mut probe = slot.tag as usize;
    while slots[probe & mask].position != EMPTY {
        probe = probe.wrapping_add(1);
    }
    slots[probe & mask] = slot;
}

/// The hash of a name: its bytes eight at a time, then mixed.
#[inline]
pub(crate) const fn text_hash(text: &str) -> u64 {
    const MULTIPLIER: u64 = 0x9e37_79b9_7f4a_7c15;
    let bytes = text.as_bytes();
    let mut state = bytes.len() as u64;
    let (words, rest) = bytes.as_chunks::<8>();
    let mut i = 0;
    while i < words.len() {
        state = (state ^ u64::from_le_bytes(words[i]))
            .wrapping_mul(MULTIPLIER)
            .rotate_left(23);
        i += 1;
    }
    state = (state ^ last_bytes(rest)).wrapping_mul(MULTIPLIER);
    mix64(state)
}

/// Up to seven bytes, little-endian, read in at most three steps (four,
/// two, and one bytes) rather than copied into a buffer.
#[inline]
const fn last_bytes(mut rest: &[u8]) -> u64 {
    let mut word = 0u64;
    let mut read = 0;
    if let [a, b, c, d, tail @ ..] = rest {
        word = u32::from_le_bytes([*a, *b, *c, *d]) as u64;
        read = 4;
        rest = tail;
    }
    if let [a, b, tail @ ..] = rest {
        word |= (u16::from_le_bytes([*a, *b]) as u64) << (8 * read);
        read += 2;
        rest = tail;
    }
    if let [a, ..] = rest {
        word |= (*a as u64) << (8 * read);
    }
    word
}

/// The hash of a pair of small identifiers.
pub(crate) fn pair_hash(first: u32, second: u32) -> u64 {
    mix64((u64::from(first) << 32) | u64::from(second))
}
