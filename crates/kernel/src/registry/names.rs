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
    /// Where each name ends in `text`; it starts where the previous one ends.
    ends: Vec<u32>,
    index: HashIndex,
}

impl Names {
    pub(crate) fn len(&self) -> usize {
        self.ends.len()
    }

    /// Panics if `number` is not below [`len`](Self::len).
    pub(crate) fn get(&self, number: u32) -> &str {
        let number = number as usize;
        let start = match number {
            0 => 0,
            _ => self.ends[number - 1] as usize,
        };
        &self.text[start..self.ends[number] as usize]
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &str> {
        (0..self.ends.len() as u32).map(|number| self.get(number))
    }

    pub(crate) fn find(&self, name: &str) -> Option<u32> {
        self.index
            .find(text_hash(name), |number| self.get(number) == name)
    }

    /// The name's number, adding it if it is new; `true` if it was added.
    pub(crate) fn insert(&mut self, name: &str) -> (u32, bool) {
        let hash = text_hash(name);
        match self.index.find(hash, |number| self.get(number) == name) {
            Some(number) => (number, false),
            None => (self.push(hash, name), true),
        }
    }

    fn push(&mut self, hash: u64, name: &str) -> u32 {
        if self.ends.capacity() == 0 {
            self.ends.reserve(FIRST_NAMES);
            self.text.reserve(FIRST_NAMES * TYPICAL_NAME_BYTES);
        }
        let number = self.ends.len() as u32;
        self.text.push_str(name);
        self.ends.push(self.text.len() as u32);
        self.index.insert(hash, number);
        number
    }
}
