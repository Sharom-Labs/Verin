//! The engine's fixed catalogue index: flattened row references and a
//! tagged open-addressing table, both initialized by the compiler.

use super::StaticNotation;
use super::StaticNotations;
use super::index::text_hash;

const EMPTY: u32 = u32::MAX;
static PLACEHOLDER: StaticNotation = StaticNotation::head("", 0);

/// Compile-time storage for all the engine's static rows, in registration order.
#[doc(hidden)]
pub struct StaticCatalogueIndex<const ROWS: usize, const SLOTS: usize> {
    rows: [&'static StaticNotation; ROWS],
    slots: [u32; SLOTS],
}

/// Erase the storage sizes once; registry lookup does not depend on them.
#[derive(Clone, Copy)]
pub(super) struct StaticIndex {
    pub(super) rows: &'static [&'static StaticNotation],
    slots: &'static [u32],
}

/// How many rows the supplied areas register in total.
#[doc(hidden)]
pub const fn static_row_count(areas: &[&[StaticNotations]]) -> usize {
    let mut count = 0;
    let mut area = 0;
    while area < areas.len() {
        let tables = areas[area];
        let mut table = 0;
        while table < tables.len() {
            count += tables[table].0.len();
            table += 1;
        }
        area += 1;
    }
    count
}

impl<const ROWS: usize, const SLOTS: usize> StaticCatalogueIndex<ROWS, SLOTS> {
    pub const fn new(areas: &[&[StaticNotations]]) -> Self {
        assert!(ROWS < u16::MAX as usize);
        assert!(SLOTS.is_power_of_two() && SLOTS >= 2 * ROWS);
        let mut rows = [&PLACEHOLDER; ROWS];
        let mut slots = [EMPTY; SLOTS];
        let mut row = 0;
        let mut area = 0;
        while area < areas.len() {
            let tables = areas[area];
            let mut table = 0;
            while table < tables.len() {
                let table_rows = tables[table].0;
                let mut i = 0;
                while i < table_rows.len() {
                    let entry = &table_rows[i];
                    rows[row] = entry;
                    place(&mut slots, text_hash(entry.name), row as u16);
                    i += 1;
                    row += 1;
                }
                table += 1;
            }
            area += 1;
        }
        assert!(row == ROWS);
        Self { rows, slots }
    }

    pub(in crate::registry) fn borrowed(&'static self) -> StaticIndex {
        StaticIndex {
            rows: &self.rows,
            slots: &self.slots,
        }
    }

    /// Rebuild from the independently registered row stream, with runtime
    /// hashing, and verify each slot as well as the row identity at each ID.
    pub(in crate::registry) fn matches(
        &self,
        rows: impl Iterator<Item = &'static StaticNotation>,
    ) -> bool {
        let mut slots = [EMPTY; SLOTS];
        let mut count = 0;
        for (i, row) in rows.enumerate() {
            if !self
                .rows
                .get(i)
                .is_some_and(|stored| std::ptr::eq(*stored, row))
            {
                return false;
            }
            place(&mut slots, text_hash(row.name), i as u16);
            count += 1;
        }
        count == ROWS && slots == self.slots
    }
}

// Probe bits and the fingerprint come from disjoint parts of the hash.
const TAG_MASK: u32 = 0xffff_0000;

const fn place(slots: &mut [u32], hash: u64, row: u16) {
    let bits = (hash >> 32) as u32;
    let mask = slots.len() - 1;
    let mut probe = hash as usize & mask;
    while slots[probe] != EMPTY {
        probe = (probe + 1) & mask;
    }
    slots[probe] = (bits & TAG_MASK) | row as u32;
}

impl StaticIndex {
    #[inline]
    pub(super) fn lookup(
        &self,
        name: &str,
        hash: u64,
        matches: impl Fn(&StaticNotation) -> bool,
    ) -> Option<u32> {
        let bits = (hash >> 32) as u32;
        let mask = self.slots.len() - 1;
        let mut probe = hash as usize & mask;
        loop {
            let slot = self.slots[probe];
            if slot == EMPTY {
                return None;
            }
            if slot & TAG_MASK == bits & TAG_MASK {
                let row = slot as u16;
                let entry = self.rows[row as usize];
                if entry.name == name && matches(entry) {
                    return Some(u32::from(row));
                }
            }
            probe = (probe + 1) & mask;
        }
    }
}
