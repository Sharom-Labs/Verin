//! Compile-time rows for plain named functions with ordinary, eager notation
//! operations. No descriptor, operation record or property map is built at
//! registry creation; only a descriptor actually requested is materialized.

use std::sync::OnceLock;

use crate::{ConstructRule, FactsRule, FunctionDescriptor};

use super::index::{self, FREE, Slot, text_hash};
use super::{
    FunctionEntry, Functions, Implementation, OperationEntry, PropertyValue, RegistrationError,
    functions::entry, names::Names,
};

pub(super) const STATIC_ID: u32 = 1 << 31;

/// Properties of a notation head, independent of any registry's key numbers.
pub struct NotationMetadata {
    pub construct: Option<ConstructRule>,
    pub facts: Option<FactsRule>,
    pub properties: &'static [(&'static str, PropertyValue)],
}

/// One declaration pairing an ordinary operation with its undecorated head.
pub struct StaticNotation {
    pub(super) name: &'static str,
    pub(super) operation: Option<OperationEntry>,
    /// Whether the name is a function head. An operation alone has none.
    has_head: bool,
    /// `None` lets the construction rule validate the argument count.
    arity: Option<u32>,
    metadata: fn(&str) -> NotationMetadata,
    descriptor: OnceLock<FunctionEntry>,
}

impl StaticNotation {
    pub const fn new(
        name: &'static str,
        arity: u32,
        implementation: Implementation,
        metadata: fn(&str) -> NotationMetadata,
    ) -> Self {
        Self {
            name,
            operation: Some(OperationEntry {
                implementation,
                checkers: (0, 0),
                cacheable: false,
                cache_when: None,
                pending_facts: None,
                structural_prefix: 0,
            }),
            has_head: true,
            arity: Some(arity),
            metadata,
            descriptor: OnceLock::new(),
        }
    }

    /// A result or notation head with no operation of its own.
    pub const fn head(name: &'static str, arity: u32) -> Self {
        Self {
            name,
            operation: None,
            has_head: true,
            arity: Some(arity),
            metadata: empty_metadata,
            descriptor: OnceLock::new(),
        }
    }

    /// An operation without a notation head. The structural prefix has the
    /// same meaning as in `RegistryBuilder::operation_with_structural_prefix`.
    pub const fn operation(
        name: &'static str,
        implementation: Implementation,
        structural_prefix: u8,
    ) -> Self {
        Self {
            name,
            operation: Some(OperationEntry {
                implementation,
                checkers: (0, 0),
                cacheable: false,
                cache_when: None,
                pending_facts: None,
                structural_prefix,
            }),
            has_head: false,
            arity: None,
            metadata: empty_metadata,
            descriptor: OnceLock::new(),
        }
    }

    pub(super) fn has_head(&self) -> bool {
        self.has_head
    }

    /// Let the construction rule validate arity for an overloaded head.
    pub const fn with_variable_arity(mut self) -> Self {
        self.arity = None;
        self
    }

    /// Supplies construction, facts and properties for a head-only row.
    pub const fn with_metadata(mut self, metadata: fn(&str) -> NotationMetadata) -> Self {
        assert!(self.has_head);
        self.metadata = metadata;
        self
    }

    pub(super) fn entry(&self) -> &FunctionEntry {
        self.descriptor.get_or_init(|| {
            let NotationMetadata {
                construct, facts, ..
            } = (self.metadata)(self.name);
            entry(FunctionDescriptor {
                name: self.name.into(),
                decorations: Default::default(),
                arity: self.arity,
                properties: Default::default(),
                construct,
                facts,
            })
        })
    }

    pub(super) fn properties(&self) -> &'static [(&'static str, PropertyValue)] {
        (self.metadata)(self.name).properties
    }
}

fn empty_metadata(_: &str) -> NotationMetadata {
    NotationMetadata {
        construct: None,
        facts: None,
        properties: &[],
    }
}

/// An immutable name-sorted table. Registry creation validates its names
/// without materializing any descriptors.
#[derive(Clone, Copy, Default)]
pub struct StaticNotations(&'static [StaticNotation]);

impl StaticNotations {
    pub const fn new(rows: &'static [StaticNotation]) -> Self {
        assert!(rows.len() < STATIC_ID as usize);
        Self(rows)
    }
}

/// Inline space covers the standard registry without allocating even when
/// more independent families are registered. Larger custom registries
/// spill by row count, not by how the caller partitions their catalogues.
pub(super) const INLINE_ROWS: usize = 128;
const INLINE_SLOTS: usize = INLINE_ROWS * 2;
const VACANT: u16 = u16::MAX;

// The initial slot uses bits 32..40; the tag uses independent high bits.
// The low byte of an occupied slot contains a row number below 128, so it
// can never look vacant. A tag match is always checked against the name.
fn inline_tag(hash: u64) -> u16 {
    (hash >> 48) as u16 & 0xff00
}

fn inline_probe(hash: u64) -> usize {
    (hash >> 32) as usize & (INLINE_SLOTS - 1)
}

pub(super) struct CatalogueIndex {
    rows: [Option<&'static StaticNotation>; INLINE_ROWS],
    more_rows: Vec<&'static StaticNotation>,
    len: usize,
    slots: [u16; INLINE_SLOTS],
    more_slots: Vec<Slot>,
}

impl Default for CatalogueIndex {
    fn default() -> Self {
        Self {
            rows: [None; INLINE_ROWS],
            more_rows: Vec::new(),
            len: 0,
            slots: [VACANT; INLINE_SLOTS],
            more_slots: Vec::new(),
        }
    }
}

impl CatalogueIndex {
    fn build(tables: &CatalogueList) -> Result<Self, RegistrationError> {
        let mut index = Self::default();
        for table in tables.iter() {
            for row in table.0 {
                if let Some(slot) = index.rows.get_mut(index.len) {
                    *slot = Some(row);
                } else {
                    index.more_rows.push(row);
                }
                index.len += 1;
            }
        }
        index.index()?;
        Ok(index)
    }

    /// Index and check collisions in one pass. Heads and operations have
    /// separate namespaces and can occupy separate slots for one spelling.
    fn index(&mut self) -> Result<(), RegistrationError> {
        if self.len > INLINE_ROWS {
            self.more_slots.resize(index::slot_count(self.len), FREE);
        }
        for position in 0..self.len as u32 {
            let row = self
                .get(STATIC_ID + position)
                .expect("registered static row");
            let name = row.name;
            let hash = text_hash(name);
            if row.has_head() && self.lookup(name, hash, StaticNotation::has_head).is_some() {
                return Err(RegistrationError::DuplicateFunction(name.into()));
            }
            if row.operation.is_some()
                && self.lookup(name, hash, |r| r.operation.is_some()).is_some()
            {
                return Err(RegistrationError::DuplicateOperation(name.into()));
            }
            if self.more_slots.is_empty() {
                let mut slot = inline_probe(hash);
                while self.slots[slot] != VACANT {
                    slot = (slot + 1) & (INLINE_SLOTS - 1);
                }
                self.slots[slot] = inline_tag(hash) | position as u16;
            } else {
                index::place(&mut self.more_slots, Slot::new(hash, position));
            }
        }
        Ok(())
    }

    fn lookup(
        &self,
        name: &str,
        hash: u64,
        matches: impl Fn(&StaticNotation) -> bool,
    ) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        if self.more_slots.is_empty() {
            let tag = inline_tag(hash);
            let mut slot = inline_probe(hash);
            loop {
                let entry = self.slots[slot];
                if entry == VACANT {
                    return None;
                }
                if entry & 0xff00 == tag {
                    let position = (entry & 0xff) as usize;
                    let row = self.rows[position].expect("indexed static row");
                    if row.name == name && matches(row) {
                        return Some(STATIC_ID + position as u32);
                    }
                }
                slot = (slot + 1) & (INLINE_SLOTS - 1);
            }
        }
        index::find(&self.more_slots, hash, |position| {
            let row = self.get(STATIC_ID + position).expect("indexed static row");
            row.name == name && matches(row)
        })
        .map(|position| STATIC_ID + position)
    }

    pub(super) fn get(&self, id: u32) -> Option<&'static StaticNotation> {
        let index = id.checked_sub(STATIC_ID)? as usize;
        if let Some(row) = self.rows.get(index) {
            *row
        } else {
            self.more_rows.get(index - INLINE_ROWS).copied()
        }
    }

    pub(super) fn rows(&self) -> impl Iterator<Item = &'static StaticNotation> + '_ {
        self.rows[..self.len.min(INLINE_ROWS)]
            .iter()
            .filter_map(|row| *row)
            .chain(self.more_rows.iter().copied())
    }
}

/// Optional process-wide storage for a fixed set of immutable catalogues.
/// The registry still validates dynamic entries and declarations on each build.
#[doc(hidden)]
#[derive(Default)]
pub struct StaticCatalogueStorage(OnceLock<CatalogueIndex>);

impl StaticCatalogueStorage {
    pub const fn new() -> Self {
        Self(OnceLock::new())
    }
}

#[derive(Default)]
pub(super) struct CatalogueList {
    // Keep the built-in sets, special-function, matrix and geometry
    // families inline even when an area splits heads from operations.
    tables: [StaticNotations; 8],
    overflow: Vec<StaticNotations>,
}

impl CatalogueList {
    pub(super) fn add(&mut self, table: StaticNotations) {
        if table.0.is_empty() {
            return;
        }
        if let Some(slot) = self.tables.iter_mut().find(|slot| slot.0.is_empty()) {
            *slot = table;
        } else {
            self.overflow.push(table);
        }
    }

    fn iter(&self) -> impl Iterator<Item = StaticNotations> + '_ {
        self.tables
            .iter()
            .take_while(|table| !table.0.is_empty())
            .chain(&self.overflow)
            .copied()
    }

    fn rows(&self) -> impl Iterator<Item = &'static StaticNotation> + '_ {
        self.iter().flat_map(|table| table.0.iter())
    }

    pub(super) fn freeze(
        self,
        storage: Option<&'static StaticCatalogueStorage>,
        functions: &Functions,
        operations: &Names,
    ) -> Result<StaticCatalogues, RegistrationError> {
        let Some(first) = self.iter().next() else {
            return Ok(StaticCatalogues::Empty);
        };
        for table in self.iter() {
            for pair in table.0.windows(2) {
                match pair[0].name.cmp(pair[1].name) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(RegistrationError::DuplicateStaticNotations);
                    }
                    std::cmp::Ordering::Greater => {
                        return Err(RegistrationError::UnsortedStaticNotations);
                    }
                }
            }
        }
        for row in self.rows() {
            let name = row.name;
            let hash = text_hash(name);
            if row.has_head()
                && functions
                    .find_hashed(hash, name, &crate::Decorations::default())
                    .is_some()
            {
                return Err(RegistrationError::DuplicateFunction(name.into()));
            }
            if row.operation.is_some() && operations.find_hashed(name, hash).is_some() {
                return Err(RegistrationError::DuplicateOperation(name.into()));
            }
        }
        if self.iter().nth(1).is_none() {
            return Ok(StaticCatalogues::Single(first));
        }
        if let Some(storage) = storage {
            let index = if let Some(index) = storage.0.get() {
                index
            } else {
                let built = CatalogueIndex::build(&self)?;
                storage.0.get_or_init(|| built)
            };
            // Callers can reuse a storage value incorrectly. Compare row
            // identities so no implementation can come from another set of
            // registers; a different set gets its own independent index.
            let mut rows = self.rows();
            if index
                .rows()
                .all(|row| rows.next().is_some_and(|other| std::ptr::eq(row, other)))
                && rows.next().is_none()
            {
                return Ok(StaticCatalogues::Shared(index));
            }
        }
        CatalogueIndex::build(&self).map(|index| StaticCatalogues::Owned(Box::new(index)))
    }
}

pub(super) enum StaticCatalogues {
    Empty,
    Single(StaticNotations),
    Shared(&'static CatalogueIndex),
    Owned(Box<CatalogueIndex>),
}

impl StaticCatalogues {
    fn index(&self) -> Option<&CatalogueIndex> {
        match self {
            Self::Shared(index) => Some(index),
            Self::Owned(index) => Some(index),
            _ => None,
        }
    }

    fn lookup(
        &self,
        name: &str,
        hash: u64,
        matches: impl Fn(&StaticNotation) -> bool,
    ) -> Option<u32> {
        match self {
            Self::Empty => None,
            Self::Single(table) => table
                .0
                .binary_search_by_key(&name, |row| row.name)
                .ok()
                .filter(|&i| matches(&table.0[i]))
                .map(|i| STATIC_ID + i as u32),
            _ => self.index()?.lookup(name, hash, matches),
        }
    }

    pub(super) fn head_id_hashed(&self, name: &str, hash: u64) -> Option<u32> {
        self.lookup(name, hash, StaticNotation::has_head)
    }

    pub(super) fn operation_id(&self, name: &str) -> Option<u32> {
        self.operation_id_hashed(name, text_hash(name))
    }

    pub(super) fn operation_id_hashed(&self, name: &str, hash: u64) -> Option<u32> {
        self.lookup(name, hash, |row| row.operation.is_some())
    }

    pub(super) fn get(&self, id: u32) -> Option<&'static StaticNotation> {
        match self {
            Self::Empty => None,
            Self::Single(table) => table.0.get(id.checked_sub(STATIC_ID)? as usize),
            _ => self.index()?.get(id),
        }
    }

    pub(super) fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Single(table) => table.0.len(),
            _ => self.index().map_or(0, |index| index.len),
        }
    }

    pub(super) fn rows(&self) -> impl Iterator<Item = &'static StaticNotation> + '_ {
        let single = if let Self::Single(table) = self {
            table.0
        } else {
            &[]
        };
        single
            .iter()
            .chain(self.index().into_iter().flat_map(CatalogueIndex::rows))
    }

    pub(super) fn head_names(&self) -> impl Iterator<Item = &str> {
        self.rows().filter(|row| row.has_head()).map(|row| row.name)
    }

    pub(super) fn operation_names(&self) -> impl Iterator<Item = &str> {
        self.rows()
            .filter(|row| row.operation.is_some())
            .map(|row| row.name)
    }
}
