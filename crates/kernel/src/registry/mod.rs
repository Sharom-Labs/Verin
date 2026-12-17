mod builder;
mod fingerprint;
mod suggest;

use std::collections::HashMap;

use crate::{
    CertificateKindDescriptor, CertificateKindId, ConstructionRecord, Ctx, Decorations,
    DomainFactsHook, Error, EvidenceLevel, Expr, FactSlotDescriptor, FactSlotId,
    FunctionDescriptor, FunctionId, Step, Value,
};

pub use builder::RegistryBuilder;

/// Identifies a public operation (`simplify`, `derivative`, ...). Resolved by
/// exact name at startup; the generated API caches the identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OperationId(pub(crate) u32);

/// An operation's implementation. Arguments arrive in declaration order.
pub type Implementation = fn(&Ctx<'_>, &[Value]) -> Result<Value, Error>;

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
/// `cedar-checking`; recording never changes an answer.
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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegistrationError {
    DuplicateFunction(String),
    DuplicateOperation(String),
    DuplicateFactSlot(String),
    DuplicateCertificateKind(String),
    /// A second crate tried to register the domain-facts hook.
    DuplicateDomainFacts,
    DuplicateProperty {
        function: String,
        key: String,
    },
    UnknownOperation(String),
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

pub(crate) struct OperationEntry {
    pub(crate) name: String,
    pub(crate) implementation: Implementation,
    pub(crate) checkers: Vec<Checker>,
    /// Calls go through the workspace's result cache, if one is attached.
    pub(crate) cacheable: bool,
}

/// The frozen registry, shared by every workspace in the process.
pub struct Registry {
    /// Process-unique; see [`Registry::id`].
    id: u64,
    builtins: Vec<Option<FunctionEntry>>,
    assigned: Vec<FunctionEntry>,
    function_index: HashMap<(String, Decorations), FunctionId>,
    /// Sorted by name, so identifiers do not depend on registration order.
    operations: Vec<OperationEntry>,
    operation_index: HashMap<String, OperationId>,
    fact_slots: Vec<FactSlotDescriptor>,
    fact_slot_index: HashMap<String, FactSlotId>,
    domain_facts: Option<DomainFactsHook>,
    property_key_index: HashMap<String, PropertyKey>,
    properties: HashMap<(FunctionId, PropertyKey), PropertyValue>,
    certificate_kinds: Vec<CertificateKindDescriptor>,
    certificate_kind_index: HashMap<String, CertificateKindId>,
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
        self.function_index
            .get(&(name.to_string(), decorations.clone()))
            .copied()
    }

    /// `None` if no crate registered the function (for example, a built-in
    /// identifier whose owning crate is not linked).
    pub fn function_descriptor(&self, id: FunctionId) -> Option<&FunctionDescriptor> {
        self.function_entry(id).map(|entry| &entry.descriptor)
    }

    pub(crate) fn function_entry(&self, id: FunctionId) -> Option<&FunctionEntry> {
        if id.0 >= FIRST_ASSIGNED_FUNCTION {
            self.assigned.get((id.0 - FIRST_ASSIGNED_FUNCTION) as usize)
        } else {
            self.builtins.get(id.0 as usize)?.as_ref()
        }
    }

    pub fn operation(&self, name: &str) -> Option<OperationId> {
        self.operation_index.get(name).copied()
    }

    /// Panics if `id` came from another registry.
    pub fn operation_name(&self, id: OperationId) -> &str {
        &self.operations[id.0 as usize].name
    }

    pub(crate) fn operation_entry(&self, id: OperationId) -> Option<&OperationEntry> {
        self.operations.get(id.0 as usize)
    }

    /// Whether calls to the operation may be answered from a result cache.
    pub fn is_cacheable(&self, id: OperationId) -> bool {
        self.operation_entry(id)
            .is_some_and(|entry| entry.cacheable)
    }

    /// The independent checkers registered for an operation.
    pub fn checkers(&self, id: OperationId) -> &[Checker] {
        self.operation_entry(id)
            .map_or(&[], |entry| &entry.checkers)
    }

    pub fn fact_slot(&self, name: &str) -> Option<FactSlotId> {
        self.fact_slot_index.get(name).copied()
    }

    pub(crate) fn fact_slots(&self) -> &[FactSlotDescriptor] {
        &self.fact_slots
    }

    pub(crate) fn domain_facts_hook(&self) -> Option<DomainFactsHook> {
        self.domain_facts
    }

    pub fn property_key(&self, name: &str) -> Option<PropertyKey> {
        self.property_key_index.get(name).copied()
    }

    pub fn property(&self, function: FunctionId, key: PropertyKey) -> Option<&PropertyValue> {
        self.properties.get(&(function, key))
    }

    pub fn certificate_kind(&self, name: &str) -> Option<CertificateKindId> {
        self.certificate_kind_index.get(name).copied()
    }

    pub fn certificate_kind_descriptor(
        &self,
        id: CertificateKindId,
    ) -> Option<&CertificateKindDescriptor> {
        self.certificate_kinds.get(id.0 as usize)
    }

    /// Exact function names close to `name`, for "did you mean" messages.
    pub fn suggest_function(&self, name: &str) -> Vec<String> {
        let mut names: Vec<&str> = self
            .function_index
            .keys()
            .map(|(name, _)| name.as_str())
            .collect();
        // The index is a hash map: sort so suggestions never depend on its order.
        names.sort_unstable();
        names.dedup();
        suggest::suggestions(name, names.into_iter())
    }

    /// Exact names that are close to `name`, for "did you mean" messages.
    pub fn suggest_operation(&self, name: &str) -> Vec<String> {
        suggest::suggestions(
            name,
            self.operations.iter().map(|entry| entry.name.as_str()),
        )
    }
}
