//! Workspace-local normalization under lifted conditions. The outer key is
//! shared by arguments using the same assumptions; cached results also mark
//! an already normalized accumulator without walking its flattened terms.

use std::mem::size_of;
use std::sync::Mutex;

use verin_execution::EngineMemory;

use crate::{Expr, IdMap};

type Rewrites = IdMap<Expr, Expr>;
type Conditions = IdMap<Box<[Expr]>, Rewrites>;

pub(crate) struct GuardMemo {
    table: Mutex<(Conditions, u64)>,
    memory: EngineMemory,
}

impl GuardMemo {
    pub(crate) fn new(memory: EngineMemory) -> Self {
        Self {
            table: Mutex::default(),
            memory,
        }
    }

    pub(crate) fn get(&self, guards: &[Expr], value: Expr) -> Option<Expr> {
        self.table
            .lock()
            .unwrap()
            .0
            .get(guards)?
            .get(&value)
            .copied()
    }

    pub(crate) fn set(&self, guards: &[Expr], value: Expr, result: Expr) {
        let mut memo = self.table.lock().unwrap();
        let (table, accounted) = &mut *memo;
        // Include the table's per-bucket control byte in the accounting.
        let entry_size = size_of::<(Expr, Expr)>() + 1;
        let bytes = if let Some(entries) = table.get_mut(guards) {
            let before = entries.capacity();
            entries.insert(value, result);
            (entries.capacity() - before) * entry_size
        } else {
            let before = table.capacity();
            let mut entries = Rewrites::default();
            entries.insert(value, result);
            let entries_size = entries.capacity() * entry_size;
            table.insert(guards.into(), entries);
            std::mem::size_of_val(guards)
                + entries_size
                + (table.capacity() - before) * (size_of::<(Box<[Expr]>, Rewrites)>() + 1)
        } as u64;
        *accounted += bytes;
        self.memory.allocate(bytes);
    }
}

impl Drop for GuardMemo {
    fn drop(&mut self) {
        self.memory.release(self.table.get_mut().unwrap().1);
    }
}
