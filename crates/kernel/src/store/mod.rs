//! One generation of a workspace's contents: nodes and their intern table,
//! symbol definitions, and pending values. Restarting a workspace replaces
//! its store; dropping a store returns every byte it accounted for.

mod arena;
mod depth;
mod intern;
mod symbol_index;

use std::borrow::Cow;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

use verin_execution::EngineMemory;

use crate::node::Node;
use crate::{
    Decorations, Error, ErrorKind, Expr, Facts, OperationId, PendingId, PendingSpec, Settings,
    SymbolId, Value,
};

use arena::{Arena, ArenaFull};
use intern::{Entry, InternTable};

/// A node with its build-time facts and content hash.
pub(crate) struct NodeRecord {
    pub(crate) node: Node,
    pub(crate) facts: Facts,
    /// The content hash as two words: a `u128` field would align the whole
    /// record to 16 bytes.
    hash: [u64; 2],
    /// Set on a call once constructing its function with exactly its
    /// arguments is known to give this node back unchanged (see
    /// `Ctx::construct`), so later constructions can return it at once:
    /// [`SETTLED`], or [`QUIET`] once that construction is also known to
    /// cite no theorem (so recording can skip it too).
    settled: AtomicU8,
    /// A call whose arguments are all scalars ([`FactBits::SCALAR`](crate::FactBits::SCALAR)):
    /// adding to it need not check them again.
    pub(crate) scalar_arguments: bool,
    /// Longest path to a leaf. Not part of expression identity.
    pub(crate) depth: u16,
}

impl NodeRecord {
    /// The content hash.
    #[inline]
    pub(crate) fn hash(&self) -> u128 {
        u128::from(self.hash[0]) | (u128::from(self.hash[1]) << 64)
    }
}

/// Settled levels of a stored call; each implies the ones before.
pub(crate) const UNSETTLED: u8 = 0;
pub(crate) const SETTLED: u8 = 1;
pub(crate) const QUIET: u8 = 2;

/// What identifies a symbol in a workspace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SymbolKey {
    Named {
        name: String,
        decorations: Decorations,
    },
    /// Created by `fresh_symbol`: identity from the invocation and a local
    /// index, never from a counter.
    Fresh {
        invocation: u128,
        local_index: u32,
        decorations: Decorations,
    },
}

pub(crate) struct SymbolRecord {
    pub(crate) key: SymbolKey,
    pub(crate) domain: Option<Expr>,
    pub(crate) hash: u128,
}

pub(crate) struct PendingEntry {
    pub(crate) spec: PendingSpec,
    /// Content key of the specification (the next free one, if another
    /// specification had that key first); also its node's identity.
    pub(crate) key: u128,
    /// Set once, when first forced.
    pub(crate) result: OnceLock<Expr>,
    pub(crate) unbounded: Option<Box<UnboundedPending>>,
}

/// The call a pending value stands for: what its content key is a hash of.
pub(crate) struct PendingCall<'a> {
    pub(crate) operation: OperationId,
    /// Owned only once a new pending value needs them.
    pub(crate) arguments: Cow<'a, [Value]>,
    pub(crate) settings: &'a Arc<Settings>,
    pub(crate) stop: Option<&'static str>,
}

impl PendingCall<'_> {
    fn is(&self, entry: &PendingEntry) -> bool {
        entry.spec.operation == self.operation
            && entry.spec.settings.result_key() == self.settings.result_key()
            && entry.unbounded.as_ref().map(|pending| pending.stop) == self.stop
            && *entry.spec.arguments == *self.arguments
    }
}

pub(crate) struct UnboundedPending {
    pub(crate) stop: &'static str,
    pub(crate) state: OnceLock<Box<dyn std::any::Any + Send + Sync>>,
}

pub(crate) struct Store {
    nodes: Arena<NodeRecord>,
    intern: InternTable,
    symbols: Arena<SymbolRecord, { arena::SPARSE }>,
    /// Keyed by user-supplied names and content keys of user-supplied
    /// arguments: keeps the standard library's randomly seeded hasher
    /// (not [`IdMap`](crate::IdMap)) against collision flooding.
    symbol_index: Mutex<HashMap<SymbolKey, Expr>>,
    operators: Mutex<HashMap<String, Expr>>,
    pendings: Arena<PendingEntry, { arena::SPARSE }>,
    /// As `symbol_index`.
    pending_index: Mutex<HashMap<u128, Expr>>,
    memory: EngineMemory,
    /// Everything this store added to `memory`, released on drop.
    accounted: AtomicU64,
    /// Node indices of the small integers `SMALL_MIN..=SMALL_MAX` once
    /// interned (`UNSET` before), so the common ones skip hashing.
    small_integers: [AtomicU32; SMALL_COUNT],
}

const SMALL_MIN: i64 = -32;
const SMALL_MAX: i64 = 255;
const SMALL_COUNT: usize = (SMALL_MAX - SMALL_MIN + 1) as usize;
const UNSET: u32 = u32::MAX;

/// Approximate bytes per intern-table and index entry.
const TABLE_ENTRY_BYTES: u64 = 24;

fn full(what: &str) -> Error {
    Error::new(
        ErrorKind::Internal,
        format!("the workspace holds the maximum number of {what}; restart it"),
    )
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

impl Store {
    pub(crate) fn new(memory: EngineMemory) -> Store {
        Store {
            nodes: Arena::new(),
            intern: InternTable::new(),
            symbols: Arena::new(),
            symbol_index: Mutex::new(HashMap::new()),
            operators: Mutex::new(HashMap::new()),
            pendings: Arena::new(),
            pending_index: Mutex::new(HashMap::new()),
            memory,
            accounted: AtomicU64::new(0),
            small_integers: [const { AtomicU32::new(UNSET) }; SMALL_COUNT],
        }
    }

    fn account(&self, bytes: u64) {
        if bytes > 0 {
            self.accounted.fetch_add(bytes, Ordering::Relaxed);
            self.memory.allocate(bytes);
        }
    }

    pub(crate) fn name_operator(&self, name: &str, operator: Expr) -> Result<(), Error> {
        let mut operators = lock(&self.operators);
        match operators.get(name) {
            Some(&previous) if previous == operator => Ok(()),
            Some(_) => Err(Error::new(
                ErrorKind::NameConflict { name: name.into() },
                format!("the operator '{name}' already has a different formula"),
            )),
            None => {
                operators.insert(name.into(), operator);
                self.account(TABLE_ENTRY_BYTES + name.len() as u64);
                Ok(())
            }
        }
    }

    // Nodes.

    #[inline]
    pub(crate) fn node(&self, index: u32) -> Option<&NodeRecord> {
        self.nodes.get(index)
    }

    /// The index of a stored node equal to `node`, if any.
    pub(crate) fn find_node(&self, node: &Node, hash: u128) -> Option<u32> {
        self.intern.find(hash as u64, |index| {
            self.nodes.get(index).is_some_and(|r| r.node == *node)
        })
    }

    /// The index of the stored call `function(arguments)`, if any.
    pub(crate) fn find_call(
        &self,
        function: crate::FunctionId,
        arguments: &[Expr],
        hash: u128,
    ) -> Option<u32> {
        self.intern.find(hash as u64, |index| {
            self.nodes.get(index).is_some_and(|r| match &r.node {
                Node::Call {
                    function: f,
                    arguments: a,
                } => *f == function && **a == *arguments,
                _ => false,
            })
        })
    }

    /// The index of the stored rational `value`, if any.
    pub(crate) fn find_rational(
        &self,
        value: &verin_arithmetic::Rational,
        hash: u128,
    ) -> Option<u32> {
        self.intern.find(hash as u64, |index| {
            self.nodes
                .get(index)
                .is_some_and(|r| matches!(&r.node, Node::Rational(stored) if **stored == *value))
        })
    }

    /// The node index of the integer `value`, if it is small and interned.
    #[inline]
    pub(crate) fn small_integer(&self, value: i64) -> Option<u32> {
        if !(SMALL_MIN..=SMALL_MAX).contains(&value) {
            return None;
        }
        let index = self.small_integers[(value - SMALL_MIN) as usize].load(Ordering::Relaxed);
        (index != UNSET).then_some(index)
    }

    /// Records the node index of an interned integer, if it is small.
    pub(crate) fn remember_small_integer(&self, value: i64, index: u32) {
        if (SMALL_MIN..=SMALL_MAX).contains(&value) {
            self.small_integers[(value - SMALL_MIN) as usize].store(index, Ordering::Relaxed);
        }
    }

    /// The index of the stored guarded value, if any.
    pub(crate) fn find_guarded(&self, value: Expr, conditions: &[Expr], hash: u128) -> Option<u32> {
        self.intern.find(hash as u64, |index| {
            self.nodes.get(index).is_some_and(|r| match &r.node {
                Node::Guarded {
                    value: v,
                    conditions: c,
                } => *v == value && **c == *conditions,
                _ => false,
            })
        })
    }

    /// Whether the stored call at `index` is settled at `level` or above.
    #[inline]
    pub(crate) fn is_settled(&self, index: u32, level: u8) -> bool {
        self.nodes
            .get(index)
            .is_some_and(|record| record.settled.load(Ordering::Relaxed) >= level)
    }

    /// Raises a stored call's settled level to at least `level`. (Racing
    /// threads can only store levels that hold, so the order of their
    /// stores does not matter.)
    pub(crate) fn settle(&self, index: u32, level: u8) {
        if let Some(record) = self.nodes.get(index)
            && record.settled.load(Ordering::Relaxed) < level
        {
            record.settled.fetch_max(level, Ordering::Relaxed);
        }
    }

    /// Stores `record` unless an equal node is already stored; either way
    /// returns the index of the one stored node.
    pub(crate) fn insert_node(&self, record: NodeRecord) -> Result<u32, Error> {
        let entry = {
            let node = &record.node;
            self.intern.entry(record.hash[0], |index| {
                self.nodes.get(index).is_some_and(|r| r.node == *node)
            })
        };
        let vacant = match entry {
            Entry::Found(index) => return Ok(index),
            Entry::Vacant(vacant) => vacant,
        };
        let bytes = record.node.heap_bytes() + facts_heap_bytes(&record.facts) + TABLE_ENTRY_BYTES;
        let (index, chunk_bytes) = self.nodes.push(record).map_err(|ArenaFull| full("nodes"))?;
        vacant.insert(index);
        self.account(bytes + chunk_bytes);
        Ok(index)
    }

    /// Interns a quiet call with facts already computed, allocating its
    /// argument storage only on a miss. No rule can run under the shard lock.
    pub(crate) fn intern_quiet_call(
        &self,
        function: crate::FunctionId,
        arguments: &[Expr],
        hash: u128,
        facts: &Facts,
    ) -> Result<u32, Error> {
        self.intern.find_or_insert(
            hash as u64,
            |index| {
                self.nodes.get(index).is_some_and(|r| {
                    matches!(&r.node, Node::Call { function: f, arguments: a }
                        if *f == function && **a == *arguments)
                })
            },
            || {
                let node = Node::Call {
                    function,
                    arguments: arguments.into(),
                };
                let record = self.record(node, facts.clone(), hash, true)?;
                record.settled.store(QUIET, Ordering::Relaxed);
                let (index, chunk_bytes) =
                    self.nodes.push(record).map_err(|ArenaFull| full("nodes"))?;
                self.account(
                    chunk_bytes + TABLE_ENTRY_BYTES + std::mem::size_of_val(arguments) as u64,
                );
                Ok(index)
            },
        )
    }

    // Symbols.

    pub(crate) fn symbol(&self, id: SymbolId) -> Option<&SymbolRecord> {
        self.symbols.get(id.0)
    }

    pub(crate) fn find_plain_symbol(&self, name: &str) -> Option<Expr> {
        symbol_index::find_plain(&lock(&self.symbol_index), name)
    }

    pub(crate) fn find_symbol(&self, key: &SymbolKey) -> Option<Expr> {
        lock(&self.symbol_index).get(key).copied()
    }

    pub(crate) fn published_symbols(&self) -> Vec<Expr> {
        lock(&self.symbol_index).values().copied().collect()
    }

    /// Stores a symbol definition and returns its identifier. The caller
    /// interns its node, then publishes it with `publish_symbol`.
    pub(crate) fn push_symbol(&self, record: SymbolRecord) -> Result<SymbolId, Error> {
        let bytes = symbol_key_bytes(&record.key) + std::mem::size_of::<SymbolRecord>() as u64;
        let (index, chunk_bytes) = self
            .symbols
            .push(record)
            .map_err(|ArenaFull| full("symbols"))?;
        self.account(bytes + chunk_bytes);
        Ok(SymbolId(index))
    }

    /// Records `expr` as the symbol for `key` unless another thread got there
    /// first; returns whichever is recorded.
    pub(crate) fn publish_symbol(&self, key: SymbolKey, expr: Expr) -> Expr {
        let bytes = symbol_key_bytes(&key) + TABLE_ENTRY_BYTES;
        let mut index = lock(&self.symbol_index);
        use std::collections::hash_map::Entry;
        match index.entry(key) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                entry.insert(expr);
                drop(index);
                self.account(bytes);
                expr
            }
        }
    }

    // Pending values.

    pub(crate) fn pending(&self, id: PendingId) -> Option<&PendingEntry> {
        self.pendings.get(id.0)
    }

    pub(crate) fn existing_pending(&self, key: u128, call: &PendingCall<'_>) -> Option<Expr> {
        self.find_pending(&lock(&self.pending_index), key, call)
            .ok()
    }

    /// The pending value of `call`, whose content key is `key`, or the key
    /// to store it under. Two calls can have one content key, as with any
    /// hash: the calls themselves decide.
    fn find_pending(
        &self,
        index: &HashMap<u128, Expr>,
        mut key: u128,
        call: &PendingCall<'_>,
    ) -> Result<Expr, u128> {
        while let Some(&existing) = index.get(&key) {
            if let Some(Node::Pending(id)) = self.node(existing.index()).map(|record| &record.node)
                && self.pending(*id).is_some_and(|entry| call.is(entry))
            {
                return Ok(existing);
            }
            key = key.wrapping_add(1);
        }
        Err(key)
    }

    /// Returns the pending value of `call`, whose content key is `key`,
    /// creating it with `create` (which receives the new entry's identifier)
    /// if it is new. `create` must not run user code: it runs under the
    /// pending-table lock.
    pub(crate) fn pending_value(
        &self,
        key: u128,
        call: PendingCall<'_>,
        facts: Facts,
        create: impl FnOnce(PendingId, Facts) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let mut index = lock(&self.pending_index);
        let key = match self.find_pending(&index, key, &call) {
            Ok(existing) => return Ok(existing),
            Err(free) => free,
        };
        let stop = call.stop;
        let spec = PendingSpec {
            operation: call.operation,
            arguments: call.arguments.into_owned(),
            settings: call.settings.clone(),
            facts: facts.clone(),
        };
        let bytes = facts_heap_bytes(&spec.facts)
            + spec.arguments.len() as u64 * std::mem::size_of::<crate::Value>() as u64
            + TABLE_ENTRY_BYTES
            + if stop.is_some() {
                std::mem::size_of::<UnboundedPending>() as u64
            } else {
                0
            };
        let entry = PendingEntry {
            spec,
            key,
            result: OnceLock::new(),
            unbounded: stop.map(|stop| {
                Box::new(UnboundedPending {
                    stop,
                    state: OnceLock::new(),
                })
            }),
        };
        let (slot, chunk_bytes) = self
            .pendings
            .push(entry)
            .map_err(|ArenaFull| full("pending values"))?;
        self.account(bytes + chunk_bytes);
        let expr = create(PendingId(slot), facts)?;
        index.insert(key, expr);
        Ok(expr)
    }
}

impl Drop for Store {
    fn drop(&mut self) {
        self.memory.release(self.accounted.load(Ordering::Relaxed));
    }
}

fn facts_heap_bytes(facts: &Facts) -> u64 {
    let expr = std::mem::size_of::<Expr>() as u64;
    let shape = facts
        .domain
        .shape
        .as_ref()
        .map_or(0, |shape| shape.0.len() as u64 * expr);
    shape + facts.slots.len() as u64 * 16
}

fn symbol_key_bytes(key: &SymbolKey) -> u64 {
    let decorations = match key {
        SymbolKey::Named { decorations, .. } | SymbolKey::Fresh { decorations, .. } => decorations,
    };
    let name = match key {
        SymbolKey::Named { name, .. } => name.len() as u64,
        SymbolKey::Fresh { .. } => 0,
    };
    let text = |t: &Option<String>| t.as_ref().map_or(0, |t| t.len() as u64);
    name + (decorations.over.len() + decorations.under.len()) as u64
        + text(&decorations.left_superscript)
        + text(&decorations.left_subscript)
}
