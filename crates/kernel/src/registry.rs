use std::collections::BTreeMap;

use crate::{
    BuiltinFunction, CertificateKindDescriptor, CertificateKindId, Ctx, Error, EvidenceLevel,
    Expr, FactSlotDescriptor, FactSlotId, FunctionDescriptor, FunctionId, Step, Value,
};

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
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RegistrationError {
    DuplicateFunction(String),
    DuplicateOperation(String),
    DuplicateFactSlot(String),
    DuplicateCertificateKind(String),
    DuplicateProperty { function: String, key: String },
    UnknownOperation(String),
    /// A declared operation has no implementation.
    Unimplemented(String),
    /// An implementation exists for an operation nobody declared.
    Undeclared(String),
}

/// Collects every crate's contributions at startup.
///
/// Each crate above the kernel exports
/// `pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError>`,
/// and the `cedar` crate calls them all, then [`RegistryBuilder::finish`].
#[derive(Default)]
pub struct RegistryBuilder {
    functions: Vec<Option<FunctionDescriptor>>,
    operations: BTreeMap<String, Implementation>,
    checkers: BTreeMap<String, Checker>,
    fact_slots: Vec<FactSlotDescriptor>,
    property_keys: BTreeMap<String, PropertyKey>,
    properties: BTreeMap<(FunctionId, PropertyKey), PropertyValue>,
    certificate_kinds: Vec<CertificateKindDescriptor>,
}

impl RegistryBuilder {
    pub fn new() -> RegistryBuilder {
        RegistryBuilder::default()
    }

    /// Registers a function with a fixed identifier.
    pub fn builtin_function(
        &mut self,
        builtin: BuiltinFunction,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        todo!("{builtin:?} {descriptor:?}")
    }

    /// Registers a function and assigns it an identifier.
    pub fn function(&mut self, descriptor: FunctionDescriptor) -> Result<FunctionId, RegistrationError> {
        todo!("{descriptor:?}")
    }

    /// Registers the implementation of a declared operation, by exact name.
    pub fn operation(&mut self, name: &str, implementation: Implementation) -> Result<(), RegistrationError> {
        todo!("{name} {:p}", implementation as *const ())
    }

    pub fn checker(&mut self, operation: &str, checker: Checker) -> Result<(), RegistrationError> {
        todo!("{operation} {:p}", checker as *const ())
    }

    pub fn fact_slot(&mut self, descriptor: FactSlotDescriptor) -> Result<FactSlotId, RegistrationError> {
        todo!("{descriptor:?}")
    }

    /// Returns the key for a property name, creating it if needed.
    pub fn property_key(&mut self, name: &str) -> PropertyKey {
        todo!("{name}")
    }

    pub fn function_property(
        &mut self,
        function: FunctionId,
        key: PropertyKey,
        value: PropertyValue,
    ) -> Result<(), RegistrationError> {
        todo!("{function:?} {key:?} {value:?}")
    }

    pub fn certificate_kind(
        &mut self,
        descriptor: CertificateKindDescriptor,
    ) -> Result<CertificateKindId, RegistrationError> {
        todo!("{descriptor:?}")
    }

    /// Freezes the registry. Fails unless every declared operation has
    /// exactly one implementation and every implementation was declared.
    pub fn finish(self, declared_operations: &[&str]) -> Result<Registry, RegistrationError> {
        todo!("{declared_operations:?}")
    }
}

/// The frozen registry, shared by every workspace in the process.
pub struct Registry {
    _private: (),
}

impl Registry {
    pub fn function(&self, name: &str) -> Option<FunctionId> {
        todo!("{name}")
    }

    pub fn function_descriptor(&self, id: FunctionId) -> &FunctionDescriptor {
        todo!("{id:?}")
    }

    pub fn operation(&self, name: &str) -> Option<OperationId> {
        todo!("{name}")
    }

    pub fn operation_name(&self, id: OperationId) -> &str {
        todo!("{id:?}")
    }

    pub fn fact_slot(&self, name: &str) -> Option<FactSlotId> {
        todo!("{name}")
    }

    pub fn property_key(&self, name: &str) -> Option<PropertyKey> {
        todo!("{name}")
    }

    pub fn property(&self, function: FunctionId, key: PropertyKey) -> Option<&PropertyValue> {
        todo!("{function:?} {key:?}")
    }

    pub fn certificate_kind(&self, name: &str) -> Option<CertificateKindId> {
        todo!("{name}")
    }

    /// Exact names that are close to `name`, for "did you mean" messages.
    pub fn suggest_operation(&self, name: &str) -> Vec<String> {
        todo!("{name}")
    }
}
