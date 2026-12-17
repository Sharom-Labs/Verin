//! Descriptors with unique names (fact slots, certificate kinds), numbered
//! in registration order.

use crate::{CertificateKindDescriptor, FactSlotDescriptor};

use super::index::{HashIndex, text_hash};

pub(crate) trait Named {
    fn name(&self) -> &str;
}

impl Named for FactSlotDescriptor {
    fn name(&self) -> &str {
        &self.name
    }
}

impl Named for CertificateKindDescriptor {
    fn name(&self) -> &str {
        &self.name
    }
}

pub(crate) struct Catalog<T> {
    items: Vec<T>,
    index: HashIndex,
}

impl<T> Default for Catalog<T> {
    fn default() -> Catalog<T> {
        Catalog {
            items: Vec::new(),
            index: HashIndex::default(),
        }
    }
}

impl<T: Named> Catalog<T> {
    pub(crate) fn items(&self) -> &[T] {
        &self.items
    }

    pub(crate) fn find(&self, name: &str) -> Option<u32> {
        self.index.find(text_hash(name), |number| {
            self.items[number as usize].name() == name
        })
    }

    /// The new item's number, or the item back if its name is taken.
    pub(crate) fn add(&mut self, item: T) -> Result<u32, T> {
        let hash = text_hash(item.name());
        let taken = self.index.find(hash, |number| {
            self.items[number as usize].name() == item.name()
        });
        match taken {
            Some(_) => Err(item),
            None => {
                let number = self.items.len() as u32;
                self.items.push(item);
                self.index.insert(hash, number);
                Ok(number)
            }
        }
    }
}
