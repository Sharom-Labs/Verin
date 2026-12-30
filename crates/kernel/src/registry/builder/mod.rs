mod finish;

use crate::{
    ApplicationFactsHook, BuiltinFunction, CertificateKindDescriptor, CertificateKindId,
    DomainFactsHook, FactSlotDescriptor, FactSlotId, FunctionDescriptor, FunctionId,
};

use super::catalog::Catalog;
use super::functions::Functions;
use super::names::Names;
use super::properties::Properties;
use super::{
    Checker, GuardRewrite, Implementation, KeepDefinedness, PropertyKey, PropertyValue,
    RegistrationError,
};

/// Room reserved by the first operation (and the first checker): past the
/// growth steps that cost most per entry, for half a kilobyte.
const FIRST_OPERATIONS: usize = 32;

/// Collects every crate's contributions at startup.
///
/// Each crate above the kernel exports
/// `pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError>`,
/// and the `verin` crate calls them all, then [`RegistryBuilder::finish`].
///
/// Every registration costs a hash and a probe, with no allocation beyond
/// the tables' amortized growth; names are stored back to back.
#[derive(Default)]
pub struct RegistryBuilder {
    functions: Functions,
    static_notations: super::static_notation::StaticCatalogues,
    /// Implemented operations in registration order, numbered by
    /// `operation_names`.
    operation_names: Names,
    operations: Vec<OperationRecord>,
    /// Every checker, in registration order.
    checkers: Vec<CheckerMention>,
    /// Operations named by a checker or a cacheable mark before they were
    /// implemented, resolved by [`finish`](Self::finish).
    early_names: Names,
    /// Cacheable marks on operations in `early_names`.
    early_cacheable: Vec<u32>,
    fact_slots: Catalog<FactSlotDescriptor>,
    domain_facts: Option<DomainFactsHook>,
    application_facts: Option<ApplicationFactsHook>,
    guard_rewrite: Option<GuardRewrite>,
    keep_definedness: Option<KeepDefinedness>,
    property_keys: Names,
    properties: Properties,
    certificate_kinds: Catalog<CertificateKindDescriptor>,
}

#[derive(Clone, Copy)]
struct OperationRecord {
    implementation: Implementation,
    cacheable: bool,
    cache_when: Option<super::CacheWhen>,
    pending_facts: Option<super::PendingFacts>,
    structural_prefix: u8,
}

struct CheckerMention {
    operation: Mention,
    /// Added by [`RegistryBuilder::checker_if_registered`].
    optional: bool,
    checker: Checker,
}

/// An operation as a checker named it.
#[derive(Clone, Copy)]
enum Mention {
    /// Numbered by `operation_names`.
    Implemented(u32),
    /// Not implemented when named; numbered by `early_names`.
    Early(u32),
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
        self.functions.add_builtin(builtin, descriptor)
    }

    /// Registers a function and assigns it an identifier.
    pub fn function(
        &mut self,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        self.functions.add(descriptor)
    }

    /// Adds an immutable catalogue of notation heads and operations.
    /// [`Self::finish`] checks that its rows are sorted and unique and that
    /// head and operation names do not collide in their respective namespaces.
    pub fn static_notations(
        &mut self,
        notations: super::StaticNotations,
    ) -> Result<(), RegistrationError> {
        self.static_notations.add(notations);
        Ok(())
    }

    /// Registers the implementation of a declared operation, by exact name.
    pub fn operation(
        &mut self,
        name: &str,
        implementation: Implementation,
    ) -> Result<(), RegistrationError> {
        self.register_operation(name, implementation, None, None, 0)
    }

    /// As [`Self::operation`], but bypass any declared result cache for
    /// calls whose arguments make the result nondeterministic.
    pub fn operation_with_cache_filter(
        &mut self,
        name: &str,
        implementation: Implementation,
        cache_when: super::CacheWhen,
    ) -> Result<(), RegistrationError> {
        self.register_operation(name, implementation, Some(cache_when), None, 0)
    }

    /// Registers an operation that can check and describe its pending result.
    pub fn operation_with_pending_facts(
        &mut self,
        name: &str,
        implementation: Implementation,
        facts: super::PendingFacts,
    ) -> Result<(), RegistrationError> {
        self.register_operation(name, implementation, None, Some(facts), 0)
    }

    /// The implementation can answer queries on a pending first argument
    /// without fully evaluating it (shape and terms of an infinite series).
    pub fn operation_with_structural_query(
        &mut self,
        name: &str,
        implementation: Implementation,
    ) -> Result<(), RegistrationError> {
        self.operation_with_structural_prefix(name, implementation, 1)
    }

    /// Leaves the first `prefix` operands for the implementation to observe.
    pub fn operation_with_structural_prefix(
        &mut self,
        name: &str,
        implementation: Implementation,
        prefix: u8,
    ) -> Result<(), RegistrationError> {
        self.register_operation(name, implementation, None, None, prefix)
    }

    /// A deferred operation whose implementation can also use the first
    /// operand's pending metadata before deciding whether to evaluate it.
    #[doc(hidden)]
    pub fn operation_with_pending_query(
        &mut self,
        name: &str,
        implementation: Implementation,
        facts: super::PendingFacts,
    ) -> Result<(), RegistrationError> {
        self.register_operation(name, implementation, None, Some(facts), 1)
    }

    fn register_operation(
        &mut self,
        name: &str,
        implementation: Implementation,
        cache_when: Option<super::CacheWhen>,
        pending_facts: Option<super::PendingFacts>,
        structural_prefix: u8,
    ) -> Result<(), RegistrationError> {
        let (_, added) = self.operation_names.insert(name);
        if !added {
            return Err(RegistrationError::DuplicateOperation(name.to_string()));
        }
        if self.operations.capacity() == 0 {
            self.operations.reserve(FIRST_OPERATIONS);
        }
        self.operations.push(OperationRecord {
            implementation,
            cacheable: false,
            cache_when,
            pending_facts,
            structural_prefix,
        });
        Ok(())
    }

    fn mention(&mut self, operation: &str) -> Mention {
        if self.checkers.capacity() == 0 {
            self.checkers.reserve(FIRST_OPERATIONS);
        }
        match self.operation_names.find(operation) {
            Some(number) => Mention::Implemented(number),
            None => Mention::Early(self.early_names.insert(operation).0),
        }
    }

    /// Adds an independent checker for an operation (several are allowed).
    /// The operation must be implemented by the time [`finish`](Self::finish)
    /// runs.
    pub fn checker(&mut self, operation: &str, checker: Checker) -> Result<(), RegistrationError> {
        let operation = self.mention(operation);
        self.checkers.push(CheckerMention {
            operation,
            optional: false,
            checker,
        });
        Ok(())
    }

    /// Adds a checker for an operation that another area may or may not
    /// register: it is kept if the operation is implemented by the time
    /// [`finish`](Self::finish) runs and dropped otherwise. A checker area
    /// uses this so that registries without that area still build.
    pub fn checker_if_registered(&mut self, operation: &str, checker: Checker) {
        let operation = self.mention(operation);
        self.checkers.push(CheckerMention {
            operation,
            optional: true,
            checker,
        });
    }

    /// Marks a declared operation as cacheable: its calls may be answered
    /// from a result cache. The operation must be implemented by the time
    /// [`finish`](Self::finish) runs.
    pub fn cacheable(&mut self, operation: &str) {
        match self.mention(operation) {
            Mention::Implemented(number) => self.operations[number as usize].cacheable = true,
            Mention::Early(number) => self.early_cacheable.push(number),
        }
    }

    /// Marks a cacheable implementation in a fixed subset of the engine.
    /// Must be called after the subset has registered its operations.
    #[doc(hidden)]
    pub fn cacheable_if_registered(&mut self, operation: &str) {
        if let Some(number) = self.operation_names.find(operation) {
            self.operations[number as usize].cacheable = true;
        }
    }

    pub fn fact_slot(
        &mut self,
        descriptor: FactSlotDescriptor,
    ) -> Result<FactSlotId, RegistrationError> {
        match self.fact_slots.add(descriptor) {
            Ok(number) => Ok(FactSlotId(number as u16)),
            Err(descriptor) => Err(RegistrationError::DuplicateFactSlot(descriptor.name)),
        }
    }

    /// Registers the hook that turns a declared symbol domain into facts.
    /// Only one crate (the one that owns sets) may register it.
    pub fn domain_facts(&mut self, hook: DomainFactsHook) -> Result<(), RegistrationError> {
        if self.domain_facts.is_some() {
            return Err(RegistrationError::DuplicateDomainFacts);
        }
        self.domain_facts = Some(hook);
        Ok(())
    }

    /// Registers the hook that gives applications of non-named heads
    /// (`f(t)` for a declared undefined function) their facts. Only one
    /// crate (the one that owns sets) may register it.
    pub fn application_facts(
        &mut self,
        hook: ApplicationFactsHook,
    ) -> Result<(), RegistrationError> {
        if self.application_facts.is_some() {
            return Err(RegistrationError::DuplicateApplicationFacts);
        }
        self.application_facts = Some(hook);
        Ok(())
    }

    /// Registers construction's optional interpreter for lifted conditions.
    pub fn guard_rewrite(&mut self, rewrite: GuardRewrite) -> Result<(), RegistrationError> {
        if self.guard_rewrite.is_some() {
            return Err(RegistrationError::DuplicateGuardRewrite);
        }
        self.guard_rewrite = Some(rewrite);
        Ok(())
    }

    /// Registers the comparison that keeps the definedness of arguments a
    /// construction rule drops.
    pub fn keep_definedness(&mut self, keep: KeepDefinedness) -> Result<(), RegistrationError> {
        if self.keep_definedness.is_some() {
            return Err(RegistrationError::DuplicateKeepDefinedness);
        }
        self.keep_definedness = Some(keep);
        Ok(())
    }

    /// Returns the key for a property name, creating it if needed.
    pub fn property_key(&mut self, name: &str) -> PropertyKey {
        PropertyKey(self.property_keys.insert(name).0)
    }

    pub fn function_property(
        &mut self,
        function: FunctionId,
        key: PropertyKey,
        value: PropertyValue,
    ) -> Result<(), RegistrationError> {
        let definedness = match (&value, (key.0 as usize) < self.property_keys.len()) {
            (PropertyValue::Flag(true), true) => {
                crate::Definedness::of_property(self.property_keys.get(key.0))
            }
            _ => None,
        };
        if self.properties.insert(function, key, value) {
            if let Some(definedness) = definedness {
                self.functions.set_definedness(function, definedness);
            }
            return Ok(());
        }
        let function = self.functions.entry(function).map_or_else(
            || format!("function #{}", function.0),
            |entry| entry.descriptor.name.clone(),
        );
        let key = match (key.0 as usize) < self.property_keys.len() {
            true => self.property_keys.get(key.0).to_string(),
            false => String::new(),
        };
        Err(RegistrationError::DuplicateProperty { function, key })
    }

    pub fn certificate_kind(
        &mut self,
        descriptor: CertificateKindDescriptor,
    ) -> Result<CertificateKindId, RegistrationError> {
        match self.certificate_kinds.add(descriptor) {
            Ok(number) => Ok(CertificateKindId(number as u16)),
            Err(descriptor) => Err(RegistrationError::DuplicateCertificateKind(descriptor.name)),
        }
    }
}
