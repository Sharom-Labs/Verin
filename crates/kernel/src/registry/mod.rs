mod builder;
mod catalog;
mod fingerprint;
mod functions;
mod index;
mod names;
mod properties;
mod static_index;
mod static_notation;
mod suggest;

use crate::{
    ApplicationFactsHook, CertificateKindDescriptor, CertificateKindId, Construction,
    ConstructionRecord, Ctx, Decorations, DomainFactsHook, Error, EvidenceLevel, Expr,
    FactSlotDescriptor, FactSlotId, FunctionDescriptor, FunctionId, Step, Value,
};

use catalog::Catalog;
use functions::Functions;
use names::Names;
use properties::Properties;

pub use builder::RegistryBuilder;
#[doc(hidden)]
pub use static_index::{StaticCatalogueIndex, static_row_count};
use static_notation::StaticCatalogues;
pub use static_notation::{NotationMetadata, StaticNotation, StaticNotations};

/// Identifies a public operation (`simplify`, `derivative`, ...). Resolved by
/// exact name at startup; the generated API caches the identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OperationId(pub(crate) u32);

/// An operation's implementation. Arguments arrive in declaration order.
pub type Implementation = fn(&Ctx<'_>, &[Value]) -> Result<Value, Error>;

/// Head of a construction that lifts guards from its arguments.
#[derive(Clone, Copy)]
pub enum GuardRewriteHead {
    Call(FunctionId),
    Apply(Expr),
}

/// Rebuilds a strict construction under the conditions lifted from its arguments.
/// Returning `None` leaves the ordinary construction in place.
pub type GuardRewrite =
    fn(&Ctx<'_>, GuardRewriteHead, &[Expr], &[Expr]) -> Result<Option<Expr>, Error>;

/// Compares a rule's changed outcome with the arguments it replaces, and
/// [requires](Construction::require) the conditions under which arguments
/// missing from the outcome were defined. `false`: they cannot be told, and
/// the rule must not apply.
pub type KeepDefinedness = fn(&mut Construction<'_, '_>, &[Expr]) -> Result<bool, Error>;

/// Checks an operation's result independently of the code that produced it.
pub type Checker = fn(&Ctx<'_>, &[Value], &Value) -> Result<EvidenceLevel, Error>;

/// Builds a formula for given arguments (for example, the derivative of
/// `sin(u)` is `cos(u)`). Formulas are built in the caller's workspace.
pub type FormulaHook = fn(&Ctx<'_>, &[Expr]) -> Result<Expr, Error>;

/// Identifies a kind of per-function property ("derivative", "numeric",
/// "lean_name", ...), registered by name by the crate that uses it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PropertyKey(pub(crate) u32);

/// A per-function property. The crate that owns the function supplies it;
/// the crate that owns the key interprets it. Neither compiles against the
/// other.
#[derive(Clone, Debug)]
pub enum PropertyValue {
    Formula(FormulaHook),
    Native(Implementation),
    Flag(bool),
    Text(String),
}

/// Receives recorded steps when recording is on. Implemented by
/// `verin-checking`; recording never changes an answer.
pub trait Recorder: Send + Sync {
    fn record(&self, step: Step);

    /// Receives a construction whose rule cited theorems, borrowed (see
    /// [`ConstructionRecord::to_step`]). The default ignores it, for
    /// recorders that keep operation steps only.
    fn record_construction(&self, step: &ConstructionRecord<'_>) {
        let _ = step;
    }

    /// Called on a thread when a [`Ctx::with_recorder`](crate::Ctx::with_recorder)
    /// scope with this recorder ends there, so a recorder that buffers
    /// steps per thread can hand them over. The default does nothing.
    fn flush(&self) {}

    /// Stages operations and constructions until their enclosing call succeeds.
    /// A diagnostic recorder that explicitly wants failed work may opt out.
    fn stage_operation(&self) -> Option<OperationRecording> {
        None
    }
}

/// A private recording scope that can publish its steps into its parent.
/// Dropping it without committing discards that call's steps.
pub struct OperationRecording {
    pub recorder: std::sync::Arc<dyn Recorder>,
    commit: Box<dyn FnOnce()>,
}

impl OperationRecording {
    pub fn new(recorder: std::sync::Arc<dyn Recorder>, commit: impl FnOnce() + 'static) -> Self {
        Self {
            recorder,
            commit: Box::new(commit),
        }
    }

    /// Publishes the scope's steps into its parent. A recorder that wraps
    /// another stages through it and commits it with its own.
    pub fn commit(self) {
        (self.commit)();
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegistrationError {
    DuplicateFunction(String),
    DuplicateOperation(String),
    DuplicateFactSlot(String),
    DuplicateCertificateKind(String),
    /// A second crate tried to register the domain-facts hook.
    DuplicateDomainFacts,
    /// A second crate tried to register the application-facts hook.
    DuplicateApplicationFacts,
    DuplicateGuardRewrite,
    DuplicateKeepDefinedness,
    DuplicateProperty {
        function: String,
        key: String,
    },
    UnknownOperation(String),
    /// A static notation operation cannot carry a registry-local checker or cache policy.
    StaticNotationPolicy(String),
    DuplicateStaticNotations,
    UnsortedStaticNotations,
    StaticCatalogueIndexMismatch,
    /// A declared operation has no implementation.
    Unimplemented(String),
    /// An implementation exists for an operation nobody declared.
    Undeclared(String),
}

/// Function identifiers from here up are assigned at registration; those
/// below are reserved for [`BuiltinFunction`](crate::BuiltinFunction).
pub(crate) const FIRST_ASSIGNED_FUNCTION: u32 = 4096;

pub(crate) struct FunctionEntry {
    pub(crate) descriptor: FunctionDescriptor,
    /// Content hash of the function's identity (name and decorations).
    pub(crate) hash: u128,
    /// The hasher state every call of the function starts from.
    pub(crate) call_prefix: u128,
}

pub(crate) type CacheWhen = fn(&crate::Ctx<'_>, &[crate::Value]) -> bool;

/// Validates a lazy call and supplies facts available without computing it.
pub type PendingFacts = fn(&Ctx<'_>, &str, &[Value]) -> Result<crate::Facts, Error>;

pub(crate) struct OperationEntry {
    pub(crate) implementation: Implementation,
    // Saved invocation hash before the argument count; catalogue rows
    // without a stored prefix still hash their name on demand.
    pub(crate) invocation_prefix: u128,
    /// Where this operation's checkers are in [`Registry`]'s flat list.
    pub(crate) checkers: (u32, u32),
    /// Calls go through the workspace's result cache, if one is attached.
    pub(crate) cacheable: bool,
    pub(crate) cache_when: Option<CacheWhen>,
    pub(crate) pending_facts: Option<PendingFacts>,
    pub(crate) structural_prefix: u8,
}

/// The frozen registry, shared by every workspace in the process.
///
/// Dynamic names use an open-addressing index. Immutable notation names
/// use a sorted catalogue. Neither lookup allocates.
pub struct Registry {
    /// Process-unique; see [`Registry::id`].
    id: u64,
    functions: Functions,
    static_notations: StaticCatalogues,
    /// Dynamic operations in registration order. Their identifiers follow
    /// name order instead; catalogue identifiers occupy a separate range.
    operation_names: Names,
    /// Each operation's name number, by identifier.
    operation_numbers: Vec<u32>,
    /// Each name number's operation identifier (the inverse).
    operation_ids: Vec<u32>,
    operations: Vec<OperationEntry>,
    /// Every operation's checkers, grouped by operation identifier.
    checkers: Vec<Checker>,
    fact_slots: Catalog<FactSlotDescriptor>,
    domain_facts: Option<DomainFactsHook>,
    application_facts: Option<ApplicationFactsHook>,
    pub(crate) guard_rewrite: Option<GuardRewrite>,
    pub(crate) keep_definedness: Option<KeepDefinedness>,
    /// Numbered by property key.
    property_keys: Names,
    properties: Properties,
    certificate_kinds: Catalog<CertificateKindDescriptor>,
}

impl Registry {
    /// A process-unique identifier, never reused (unlike an address), so
    /// caches keyed by registry cannot go stale when a registry is dropped
    /// and another is created.
    pub fn id(&self) -> u64 {
        self.id
    }

    /// The function with this exact name and no decorations.
    pub fn function(&self, name: &str) -> Option<FunctionId> {
        self.decorated_function(name, &Decorations::default())
    }

    /// The function with this exact name and decorations.
    pub fn decorated_function(&self, name: &str, decorations: &Decorations) -> Option<FunctionId> {
        let hash = index::text_hash(name);
        self.functions
            .find_hashed(hash, name, decorations)
            .or_else(|| {
                decorations
                    .is_empty()
                    .then(|| self.static_notations.head_id(name, hash))
                    .flatten()
                    .map(FunctionId)
            })
    }

    /// `None` if no crate registered the function (for example, a built-in
    /// identifier whose owning crate is not linked).
    pub fn function_descriptor(&self, id: FunctionId) -> Option<&FunctionDescriptor> {
        self.function_entry(id).map(|entry| &entry.descriptor)
    }

    /// Every registered function, in a fixed order.
    pub fn functions(&self) -> impl Iterator<Item = (FunctionId, &FunctionDescriptor)> {
        self.functions
            .ids()
            .chain(self.static_notations.head_ids())
            .filter_map(|id| Some((id, self.function_descriptor(id)?)))
    }

    pub(crate) fn function_entry(&self, id: FunctionId) -> Option<&FunctionEntry> {
        if id.0 < static_notation::STATIC_ID {
            self.functions.entry(id)
        } else {
            self.static_notations
                .get(id.0)
                .filter(|row| row.has_head())
                .map(StaticNotation::entry)
        }
    }

    pub fn operation(&self, name: &str) -> Option<OperationId> {
        let hash = index::text_hash(name);
        match self.operation_names.find_hashed(name, hash) {
            Some(number) => Some(OperationId(self.operation_ids[number as usize])),
            None => self
                .static_notations
                .operation_id(name, hash)
                .map(OperationId),
        }
    }

    /// Panics if `id` came from another registry.
    pub fn operation_name(&self, id: OperationId) -> &str {
        if id.0 < static_notation::STATIC_ID {
            self.operation_names
                .get(self.operation_numbers[id.0 as usize])
        } else {
            self.static_notations
                .get(id.0)
                .expect("indexed static operation")
                .name
        }
    }

    pub(crate) fn operation_entry(&self, id: OperationId) -> Option<&OperationEntry> {
        self.operations.get(id.0 as usize).or_else(|| {
            self.static_notations
                .get(id.0)
                .and_then(|row| row.operation.as_ref())
        })
    }

    /// Whether calls to the operation may be answered from a result cache.
    pub fn is_cacheable(&self, id: OperationId) -> bool {
        self.operation_entry(id)
            .is_some_and(|entry| entry.cacheable)
    }

    /// The independent checkers registered for an operation.
    pub fn checkers(&self, id: OperationId) -> &[Checker] {
        self.operation_entry(id).map_or(&[], |entry| {
            &self.checkers[entry.checkers.0 as usize..entry.checkers.1 as usize]
        })
    }

    pub fn fact_slot(&self, name: &str) -> Option<FactSlotId> {
        self.fact_slots
            .find(name)
            .map(|number| FactSlotId(number as u16))
    }

    pub(crate) fn fact_slots(&self) -> &[FactSlotDescriptor] {
        self.fact_slots.items()
    }

    pub(crate) fn domain_facts_hook(&self) -> Option<DomainFactsHook> {
        self.domain_facts
    }

    pub(crate) fn application_facts_hook(&self) -> Option<ApplicationFactsHook> {
        self.application_facts
    }

    pub fn property_key(&self, name: &str) -> Option<PropertyKey> {
        self.property_keys.find(name).map(PropertyKey)
    }

    pub fn property(&self, function: FunctionId, key: PropertyKey) -> Option<&PropertyValue> {
        if let Some(row) = self.static_notations.get(function.0)
            && (key.0 as usize) < self.property_keys.len()
        {
            let name = self.property_keys.get(key.0);
            if let Some((_, value)) = row.properties().iter().find(|(k, _)| *k == name) {
                return Some(value);
            }
        }
        self.properties.get(function, key)
    }

    pub fn certificate_kind(&self, name: &str) -> Option<CertificateKindId> {
        self.certificate_kinds
            .find(name)
            .map(|number| CertificateKindId(number as u16))
    }

    pub fn certificate_kind_descriptor(
        &self,
        id: CertificateKindId,
    ) -> Option<&CertificateKindDescriptor> {
        self.certificate_kinds.items().get(id.0 as usize)
    }

    /// Rank close spellings among an operation's exact text choices.
    pub fn suggest_choices<'a>(
        name: &str,
        choices: impl IntoIterator<Item = &'a str>,
    ) -> Vec<String> {
        suggest::suggestions(name, choices.into_iter())
    }

    /// Exact function names close to `name`, for "did you mean" messages.
    pub fn suggest_function(&self, name: &str) -> Vec<String> {
        suggest::suggestions(
            name,
            self.functions
                .entries()
                .map(|entry| entry.descriptor.name.as_str())
                .chain(self.static_notations.head_names()),
        )
    }

    /// Exact names that are close to `name`, for "did you mean" messages.
    pub fn suggest_operation(&self, name: &str) -> Vec<String> {
        suggest::suggestions(
            name,
            self.operation_names
                .iter()
                .chain(self.static_notations.operation_names()),
        )
    }
}
