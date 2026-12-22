//! Names stored back to back in one string, numbered densely in insertion
//! order and found through a [`HashIndex`]: registering a name costs no
//! allocation of its own.

use super::index::{HashIndex, text_hash};

/// Room reserved by the first name: past the handful of growth steps that
/// cost most per name, for under a kilobyte.
const FIRST_NAMES: usize = 32;
const TYPICAL_NAME_BYTES: usize = 16;

#[derive(Default)]
pub(crate) struct Names {
    text: String,
    /// Where each name starts and ends in `text`.
    spans: Vec<(u32, u32)>,
    index: HashIndex,
}

impl Names {
    pub(crate) fn len(&self) -> usize {
        self.spans.len()
    }

    /// Panics if `number` is not below [`len`](Self::len).
    #[inline]
    pub(crate) fn get(&self, number: u32) -> &str {
        let (start, end) = self.spans[number as usize];
        &self.text[start as usize..end as usize]
    }

    /// Whether name `number` is `name`: compares bytes, so no character
    /// boundaries are checked.
    #[inline]
    fn is(&self, number: u32, name: &str) -> bool {
        let (start, end) = self.spans[number as usize];
        &self.text.as_bytes()[start as usize..end as usize] == name.as_bytes()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &str> {
        (0..self.spans.len() as u32).map(|number| self.get(number))
    }

    #[inline]
    pub(crate) fn find(&self, name: &str) -> Option<u32> {
        self.find_hashed(name, text_hash(name))
    }

    #[inline]
    pub(super) fn find_hashed(&self, name: &str, hash: u64) -> Option<u32> {
        self.index.find(hash, |number| self.is(number, name))
    }

    /// The name's number, adding it if it is new; `true` if it was added.
    pub(crate) fn insert(&mut self, name: &str) -> (u32, bool) {
        let hash = text_hash(name);
        match self.index.find(hash, |number| self.is(number, name)) {
            Some(number) => (number, false),
            None => (self.push(hash, name), true),
        }
    }

    fn push(&mut self, hash: u64, name: &str) -> u32 {
        if self.spans.capacity() == 0 {
            self.spans.reserve(FIRST_NAMES);
            self.text.reserve(FIRST_NAMES * TYPICAL_NAME_BYTES);
        }
        let number = self.spans.len() as u32;
        let start = self.text.len() as u32;
        self.text.push_str(name);
        self.spans.push((start, self.text.len() as u32));
        self.index.insert(hash, number);
        number
    }
}
