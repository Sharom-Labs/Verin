//! Freezing the builder into a [`Registry`].

use std::sync::atomic::{AtomicU64, Ordering};

use super::{CheckerMention, Mention, OperationRecord, RegistryBuilder};
use crate::registry::names::Names;
use crate::registry::{Checker, OperationEntry, RegistrationError, Registry};

/// Source of [`Registry::id`] values; starts at 1 so 0 never names a registry.
static NEXT_REGISTRY_ID: AtomicU64 = AtomicU64::new(1);

impl RegistryBuilder {
    /// Freezes the registry. Fails unless every declared operation has
    /// exactly one implementation and every implementation was declared.
    /// Problems are reported in name order, unimplemented ones first.
    pub fn finish(self, declared_operations: &[&str]) -> Result<Registry, RegistrationError> {
        self.finish_inner(Some(declared_operations))
    }

    /// Freeze a fixed configuration already checked with [`Self::finish`]
    /// in registration tests. Runtime-composed registries must use `finish`.
    /// Skips walking the immutable catalogues and declared name list.
    #[doc(hidden)]
    pub fn finish_prevalidated<const N: usize, const S: usize>(
        mut self,
        index: &'static crate::StaticCatalogueIndex<N, S>,
    ) -> Result<Registry, RegistrationError> {
        self.static_notations.index = Some(index.borrowed());
        self.finish_inner(None)
    }

    /// Check the fixed index against the registrar's own independent row list.
    #[doc(hidden)]
    pub fn validate_static_index<const N: usize, const S: usize>(
        &self,
        index: &crate::StaticCatalogueIndex<N, S>,
    ) -> Result<(), RegistrationError> {
        if !index.matches(self.static_notations.rows()) {
            return Err(RegistrationError::StaticCatalogueIndexMismatch);
        }
        Ok(())
    }

    /// Freeze a fixed subset of the engine with its own immutable index,
    /// retaining the checked builder's namespace and declaration validation.
    #[doc(hidden)]
    pub fn finish_indexed<const N: usize, const S: usize>(
        mut self,
        declared: &[&str],
        index: &'static crate::StaticCatalogueIndex<N, S>,
    ) -> Result<Registry, RegistrationError> {
        self.validate_static_index(index)?;
        self.static_notations.index = Some(index.borrowed());
        self.finish_inner(Some(declared))
    }

    fn finish_inner(self, declared: Option<&[&str]>) -> Result<Registry, RegistrationError> {
        let RegistryBuilder {
            functions,
            static_notations,
            operation_names,
            mut operations,
            checkers,
            early_names,
            early_cacheable,
            fact_slots,
            domain_facts,
            application_facts,
            guard_rewrite,
            property_keys,
            properties,
            certificate_kinds,
        } = self;
        if let Some(declared) = declared {
            static_notations.validate(&functions, &operation_names)?;
            check_declared(&operation_names, &static_notations, declared)?;
            // Catalogue operations intentionally have neither cache entries
            // nor registry-local checkers. Never discard a requested policy.
            if let Some(name) = early_names.iter().find(|name| {
                static_notations
                    .operation_id(name, crate::registry::index::text_hash(name))
                    .is_some()
            }) {
                return Err(RegistrationError::StaticNotationPolicy(name.into()));
            }
        }
        // The operation each early name turned out to be, if any.
        let early: Vec<Option<u32>> = early_names
            .iter()
            .map(|name| operation_names.find(name))
            .collect();
        check_mentions(&checkers, &early_cacheable, &early_names, &early)?;
        for number in early_cacheable {
            if let Some(operation) = early[number as usize] {
                operations[operation as usize].cacheable = true;
            }
        }
        let order = name_order(&operation_names);
        let mut rank = vec![0u32; order.len()];
        for (position, number) in order.iter().enumerate() {
            rank[*number as usize] = position as u32;
        }
        let (checkers, ranges) = grouped_checkers(checkers, &early, &rank);
        let entries = order
            .iter()
            .zip(ranges)
            .map(|(number, checkers)| {
                let OperationRecord {
                    implementation,
                    cacheable,
                    cache_when,
                    pending_facts,
                    structural_prefix,
                } = operations[*number as usize];
                OperationEntry {
                    implementation,
                    checkers,
                    cacheable,
                    cache_when,
                    pending_facts,
                    structural_prefix,
                }
            })
            .collect();
        Ok(Registry {
            id: NEXT_REGISTRY_ID.fetch_add(1, Ordering::Relaxed),
            functions,
            static_notations,
            operation_names,
            operation_numbers: order,
            operation_ids: rank,
            operations: entries,
            checkers,
            fact_slots,
            domain_facts,
            application_facts,
            guard_rewrite,
            property_keys,
            properties,
            certificate_kinds,
        })
    }
}

/// Fails unless every declared operation is implemented and every
/// implemented one is declared; each kind of problem in name order.
fn check_declared(
    names: &Names,
    statics: &crate::registry::StaticCatalogues,
    declared: &[&str],
) -> Result<(), RegistrationError> {
    let mut is_declared = vec![false; names.len()];
    let mut unimplemented: Option<&str> = None;
    let mut declared_static = vec![false; statics.len()];
    for name in declared {
        let hash = crate::registry::index::text_hash(name);
        match names.find_hashed(name, hash) {
            Some(number) => is_declared[number as usize] = true,
            None => match statics.operation_id(name, hash) {
                Some(id) => {
                    declared_static[(id - crate::registry::static_notation::STATIC_ID) as usize] =
                        true
                }
                None => unimplemented = Some(unimplemented.map_or(*name, |first| first.min(*name))),
            },
        }
    }
    if let Some(name) = unimplemented {
        return Err(RegistrationError::Unimplemented(name.to_string()));
    }
    let undeclared = (0..names.len() as u32)
        .filter(|number| !is_declared[*number as usize])
        .map(|number| names.get(number))
        .chain(
            statics
                .rows()
                .zip(declared_static.iter())
                .filter_map(|(row, marked)| {
                    (!marked && row.operation.is_some()).then_some(row.name)
                }),
        )
        .min();
    match undeclared {
        Some(name) => Err(RegistrationError::Undeclared(name.to_string())),
        None => Ok(()),
    }
}

/// Fails unless every checker (except optional ones) and every cacheable
/// mark names an operation implemented by now: checkers first, then marks,
/// each in name order.
fn check_mentions(
    checkers: &[CheckerMention],
    early_cacheable: &[u32],
    early_names: &Names,
    early: &[Option<u32>],
) -> Result<(), RegistrationError> {
    let unknown = |number: &u32| early[*number as usize].is_none();
    let unknown_checker = checkers
        .iter()
        .filter_map(|mention| match mention.operation {
            Mention::Early(number) if !mention.optional => Some(number),
            _ => None,
        })
        .filter(unknown)
        .map(|number| early_names.get(number))
        .min();
    let unknown_cacheable = early_cacheable
        .iter()
        .copied()
        .filter(unknown)
        .map(|number| early_names.get(number))
        .min();
    match unknown_checker.or(unknown_cacheable) {
        Some(name) => Err(RegistrationError::UnknownOperation(name.to_string())),
        None => Ok(()),
    }
}

/// The operations' numbers in name order: operation identifiers do not
/// depend on registration order.
fn name_order(names: &Names) -> Vec<u32> {
    // Sorting plain numbers, each a name's prefix above its number, orders
    // the names by prefix with no name read; only names that share their
    // first eight bytes are then compared in full.
    let mut keys: Vec<u128> = (0..names.len() as u32)
        .map(|number| (u128::from(prefix_key(names.get(number))) << 64) | u128::from(number))
        .collect();
    keys.sort_unstable();
    let mut order: Vec<u32> = keys.iter().map(|key| *key as u32).collect();
    let mut start = 0;
    while start < keys.len() {
        let prefix = keys[start] >> 64;
        let mut end = start + 1;
        while end < keys.len() && keys[end] >> 64 == prefix {
            end += 1;
        }
        if end - start > 1 {
            order[start..end].sort_unstable_by(|a, b| names.get(*a).cmp(names.get(*b)));
        }
        start = end;
    }
    order
}

/// The first eight bytes of `name`, zero-padded, as a big-endian number.
/// Names whose keys differ are in the same order as their keys: a shorter
/// name padded with zeros sorts before any longer name it starts.
fn prefix_key(name: &str) -> u64 {
    let mut prefix = [0u8; 8];
    let length = name.len().min(8);
    prefix[..length].copy_from_slice(&name.as_bytes()[..length]);
    u64::from_be_bytes(prefix)
}

/// Every kept checker grouped by operation identifier (`rank`), each
/// operation's required checkers first, then its optional ones, each in
/// registration order; and each operation's range in that list. Optional
/// checkers of operations never implemented are dropped.
fn grouped_checkers(
    mentions: Vec<CheckerMention>,
    early: &[Option<u32>],
    rank: &[u32],
) -> (Vec<Checker>, Vec<(u32, u32)>) {
    // One list per operation and kind (required, optional), chained through
    // `next` in registration order: linear, with no sort.
    const END: u32 = u32::MAX;
    let mut first = vec![END; 2 * rank.len()];
    let mut last = vec![END; 2 * rank.len()];
    let mut next = vec![END; mentions.len()];
    for (index, mention) in mentions.iter().enumerate() {
        let operation = match mention.operation {
            Mention::Implemented(number) => Some(number),
            Mention::Early(number) => early[number as usize],
        };
        if let Some(operation) = operation {
            let list = 2 * rank[operation as usize] as usize + usize::from(mention.optional);
            match last[list] {
                END => first[list] = index as u32,
                previous => next[previous as usize] = index as u32,
            }
            last[list] = index as u32;
        }
    }
    let mut checkers = Vec::with_capacity(mentions.len());
    let mut ranges = Vec::with_capacity(rank.len());
    for operation in 0..rank.len() {
        let start = checkers.len() as u32;
        for list in [2 * operation, 2 * operation + 1] {
            let mut index = first[list];
            while index != END {
                checkers.push(mentions[index as usize].checker);
                index = next[index as usize];
            }
        }
        ranges.push((start, checkers.len() as u32));
    }
    (checkers, ranges)
}
