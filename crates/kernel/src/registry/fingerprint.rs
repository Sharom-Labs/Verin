//! A content hash of what a registry declares, for cache keys.

use crate::hash::{ContentHasher, tag};

use super::Registry;

impl Registry {
    /// A stable 128-bit hash of the registry's declared surface: operation
    /// names and which are cacheable, functions (name and decorations),
    /// certificate kinds with their payload versions, fact slots, property
    /// names and which functions carry them, and whether a domain-facts hook
    /// is registered. Independent of registration order.
    ///
    /// Two registries with equal fingerprints declare the same things; they
    /// may still behave differently (an implementation can change without
    /// its name changing), so a cache also keys on the engine's source.
    pub fn fingerprint(&self) -> u128 {
        let mut hasher = ContentHasher::new(tag::REGISTRY);
        hasher.length(self.operations.len());
        for entry in &self.operations {
            hasher.text(&entry.name);
            hasher.byte(u8::from(entry.cacheable));
        }
        let mut functions: Vec<u128> = self
            .builtins
            .iter()
            .flatten()
            .chain(&self.assigned)
            .map(|entry| entry.hash)
            .collect();
        functions.sort_unstable();
        hasher.length(functions.len());
        for function in functions {
            hasher.u128(function);
        }
        let mut kinds: Vec<(&str, u32)> = self
            .certificate_kinds
            .iter()
            .map(|kind| (kind.name.as_str(), kind.format_version))
            .collect();
        kinds.sort_unstable();
        hasher.length(kinds.len());
        for (name, version) in kinds {
            hasher.text(name);
            hasher.u32(version);
        }
        let mut slots: Vec<&str> = self.fact_slots.iter().map(|s| s.name.as_str()).collect();
        slots.sort_unstable();
        hasher.length(slots.len());
        for slot in slots {
            hasher.text(slot);
        }
        let mut key_names: Vec<(&str, u32)> = self
            .property_key_index
            .iter()
            .map(|(name, key)| (name.as_str(), key.0))
            .collect();
        key_names.sort_unstable();
        let mut properties: Vec<(u128, &str)> = self
            .properties
            .keys()
            .filter_map(|(function, key)| {
                let function = self.function_entry(*function)?.hash;
                let name = key_names.iter().find(|(_, k)| *k == key.0)?.0;
                Some((function, name))
            })
            .collect();
        properties.sort_unstable();
        hasher.length(key_names.len());
        for (name, _) in &key_names {
            hasher.text(name);
        }
        hasher.length(properties.len());
        for (function, name) in properties {
            hasher.u128(function);
            hasher.text(name);
        }
        hasher.byte(u8::from(self.domain_facts.is_some()));
        hasher.finish()
    }
}
