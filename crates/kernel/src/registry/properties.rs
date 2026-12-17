//! Per-function properties, keyed by function and property key.

use crate::FunctionId;

use super::index::{HashIndex, pair_hash};
use super::{PropertyKey, PropertyValue};

#[derive(Default)]
pub(crate) struct Properties {
    entries: Vec<(FunctionId, PropertyKey, PropertyValue)>,
    index: HashIndex,
}

impl Properties {
    pub(crate) fn get(&self, function: FunctionId, key: PropertyKey) -> Option<&PropertyValue> {
        let position = self.index.find(pair_hash(function.0, key.0), |position| {
            let (f, k, _) = &self.entries[position as usize];
            *f == function && *k == key
        })?;
        Some(&self.entries[position as usize].2)
    }

    /// Adds a property; `false` (and nothing added) if the function already
    /// has one under this key.
    pub(crate) fn insert(
        &mut self,
        function: FunctionId,
        key: PropertyKey,
        value: PropertyValue,
    ) -> bool {
        if self.get(function, key).is_some() {
            return false;
        }
        let position = self.entries.len() as u32;
        self.entries.push((function, key, value));
        self.index.insert(pair_hash(function.0, key.0), position);
        true
    }

    /// Every function and key that has a property, in registration order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = (FunctionId, PropertyKey)> + '_ {
        self.entries
            .iter()
            .map(|(function, key, _)| (*function, *key))
    }
}
