//! Names stored back to back in one string, numbered densely in insertion
//! order and found through a [`HashIndex`]: registering a name costs no
//! allocation of its own.

use super::index::{HashIndex, text_hash};

#[derive(Default)]
pub(crate) struct Names {
    text: String,
    /// Where each name ends in `text`; it starts where the previous one ends.
    ends: Vec<u32>,
    index: HashIndex,
}

impl Names {
    /// Room for `count` names of `bytes` bytes in total without growing.
    pub(crate) fn with_capacity(count: usize, bytes: usize) -> Names {
        Names {
            text: String::with_capacity(bytes),
            ends: Vec::with_capacity(count),
            index: HashIndex::with_capacity(count),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.ends.len()
    }

    /// Total bytes of all names.
    pub(crate) fn bytes(&self) -> usize {
        self.text.len()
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

    /// Adds a name known to be new.
    pub(crate) fn push_new(&mut self, name: &str) -> u32 {
        self.push(text_hash(name), name)
    }

    fn push(&mut self, hash: u64, name: &str) -> u32 {
        let number = self.ends.len() as u32;
        self.text.push_str(name);
        self.ends.push(self.text.len() as u32);
        self.index.insert(hash, number);
        number
    }
}
