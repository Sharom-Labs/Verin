//! Registered functions, built up by the builder and moved unchanged into
//! the frozen registry.

use crate::hash::{call_prefix, function_hash};
use crate::{BuiltinFunction, Decorations, Definedness, FunctionDescriptor, FunctionId};

use super::index::{HashIndex, text_hash};
use super::{FIRST_ASSIGNED_FUNCTION, FunctionEntry, RegistrationError};

#[derive(Default)]
pub(crate) struct Functions {
    builtins: Vec<Option<FunctionEntry>>,
    assigned: Vec<FunctionEntry>,
    /// Keyed by the hash of the name alone, so a lookup hashes no
    /// decorations; names with several decorations share a hash.
    index: HashIndex,
}

impl Functions {
    pub(crate) fn entry(&self, id: FunctionId) -> Option<&FunctionEntry> {
        if id.0 >= FIRST_ASSIGNED_FUNCTION {
            self.assigned.get((id.0 - FIRST_ASSIGNED_FUNCTION) as usize)
        } else {
            self.builtins.get(id.0 as usize)?.as_ref()
        }
    }

    pub(crate) fn set_definedness(&mut self, id: FunctionId, definedness: Definedness) {
        let entry = if id.0 >= FIRST_ASSIGNED_FUNCTION {
            self.assigned
                .get_mut((id.0 - FIRST_ASSIGNED_FUNCTION) as usize)
        } else {
            self.builtins
                .get_mut(id.0 as usize)
                .and_then(Option::as_mut)
        };
        if let Some(entry) = entry {
            entry.descriptor.properties.definedness = definedness;
        }
    }

    /// Every registered function, built-in ones first.
    pub(crate) fn entries(&self) -> impl Iterator<Item = &FunctionEntry> {
        self.builtins.iter().flatten().chain(&self.assigned)
    }

    /// Their identifiers, in the same order.
    pub(super) fn ids(&self) -> impl Iterator<Item = FunctionId> + '_ {
        (0..self.builtins.len() as u32)
            .filter(|id| self.builtins[*id as usize].is_some())
            .chain((FIRST_ASSIGNED_FUNCTION..).take(self.assigned.len()))
            .map(FunctionId)
    }

    pub(super) fn find_hashed(
        &self,
        hash: u64,
        name: &str,
        decorations: &Decorations,
    ) -> Option<FunctionId> {
        self.index
            .find(hash, |id| {
                self.entry(FunctionId(id)).is_some_and(|entry| {
                    entry.descriptor.name == name && entry.descriptor.decorations == *decorations
                })
            })
            .map(FunctionId)
    }

    /// Registers a function with a fixed identifier.
    pub(crate) fn add_builtin(
        &mut self,
        builtin: BuiltinFunction,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        let id = builtin.id();
        let index = id.0 as usize;
        if self.builtins.get(index).is_some_and(Option::is_some) {
            return Err(RegistrationError::DuplicateFunction(descriptor.name));
        }
        let hash = self.claim_name(&descriptor)?;
        if self.builtins.len() <= index {
            self.builtins.resize_with(index + 1, || None);
        }
        self.builtins[index] = Some(entry(descriptor));
        self.index.insert(hash, id.0);
        Ok(id)
    }

    /// Registers a function and assigns it an identifier.
    pub(crate) fn add(
        &mut self,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        let id = FunctionId(FIRST_ASSIGNED_FUNCTION + self.assigned.len() as u32);
        let hash = self.claim_name(&descriptor)?;
        self.assigned.push(entry(descriptor));
        self.index.insert(hash, id.0);
        Ok(id)
    }

    /// The hash to index the function under, if its name and decorations
    /// are not taken.
    fn claim_name(&self, descriptor: &FunctionDescriptor) -> Result<u64, RegistrationError> {
        let hash = text_hash(&descriptor.name);
        match self.find_hashed(hash, &descriptor.name, &descriptor.decorations) {
            Some(_) => Err(RegistrationError::DuplicateFunction(
                descriptor.name.clone(),
            )),
            None => Ok(hash),
        }
    }
}

pub(super) fn entry(descriptor: FunctionDescriptor) -> FunctionEntry {
    let hash = function_hash(&descriptor.name, &descriptor.decorations);
    FunctionEntry {
        hash,
        call_prefix: call_prefix(hash),
        descriptor,
    }
}
