//! A digest of what a registry declares: part of a build's identity.

use crate::Decorations;
use crate::hash::{ContentDigest, Words, tag};

use super::Registry;

impl Registry {
    /// A stable 128-bit digest (of SHA-256) of the registry's declared
    /// surface: operation names and which are cacheable, functions (name and
    /// decorations), certificate kinds with their payload versions, fact slots, property
    /// names and which functions carry them, and whether the domain-facts
    /// and application-facts hooks are registered. Independent of registration order.
    ///
    /// Two registries with equal fingerprints declare the same things; they
    /// may still behave differently (an implementation can change without
    /// its name changing), so a cache also keys on the engine's source.
    pub fn fingerprint(&self) -> u128 {
        let mut hasher = ContentDigest::new(tag::REGISTRY);
        let mut static_operations: Vec<_> = self.static_notations.operation_names().collect();
        static_operations.sort_unstable();
        hasher.length(self.operations.len() + static_operations.len());
        let mut statics = static_operations.into_iter().peekable();
        for (number, entry) in self.operation_numbers.iter().zip(&self.operations) {
            let name = self.operation_names.get(*number);
            while let Some(earlier) = statics.next_if(|other| *other < name) {
                hasher.text(earlier);
                hasher.byte(0);
            }
            hasher.text(name);
            hasher.byte(u8::from(entry.cacheable));
        }
        for name in statics {
            hasher.text(name);
            hasher.byte(0);
        }
        // Names in full, not their hashes: nothing compares them later.
        let plain = &Decorations::default();
        let mut functions: Vec<(&str, &Decorations)> = self
            .functions
            .entries()
            .map(|entry| (&*entry.descriptor.name, &entry.descriptor.decorations))
            .chain(self.static_notations.head_names().map(|name| (name, plain)))
            .collect();
        functions.sort_unstable();
        hasher.length(functions.len());
        for (name, decorations) in functions {
            hasher.text(name);
            hasher.decorations(decorations);
        }
        let mut kinds: Vec<(&str, u32)> = self
            .certificate_kinds
            .items()
            .iter()
            .map(|kind| (kind.name.as_str(), kind.format_version))
            .collect();
        kinds.sort_unstable();
        hasher.length(kinds.len());
        for (name, version) in kinds {
            hasher.text(name);
            hasher.u32(version);
        }
        let mut slots: Vec<&str> = self
            .fact_slots
            .items()
            .iter()
            .map(|s| s.name.as_str())
            .collect();
        slots.sort_unstable();
        hasher.length(slots.len());
        for slot in slots {
            hasher.text(slot);
        }
        let mut key_names: Vec<&str> = self.property_keys.iter().collect();
        key_names.sort_unstable();
        let mut properties: Vec<((&str, &Decorations), &str)> = self
            .properties
            .keys()
            .filter_map(|(function, key)| {
                let descriptor = &self.function_entry(function)?.descriptor;
                let function = (&*descriptor.name, &descriptor.decorations);
                Some((function, self.property_keys.get(key.0)))
            })
            .chain(self.static_notations.rows().flat_map(|row| {
                row.properties()
                    .iter()
                    .map(move |(name, _)| ((row.name, plain), *name))
            }))
            .collect();
        properties.sort_unstable();
        hasher.length(key_names.len());
        for name in &key_names {
            hasher.text(name);
        }
        hasher.length(properties.len());
        for (function, name) in properties {
            hasher.text(function.0);
            hasher.decorations(function.1);
            hasher.text(name);
        }
        hasher.byte(u8::from(self.domain_facts.is_some()));
        hasher.byte(u8::from(self.application_facts.is_some()));
        if self.guard_rewrite.is_some() {
            hasher.byte(1);
        }
        if self.keep_definedness.is_some() {
            hasher.byte(2);
        }
        hasher.finish()
    }
}
