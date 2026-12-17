use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicU64, Ordering};

use crate::hash::{call_prefix, function_hash};
use crate::{
    BuiltinFunction, CertificateKindDescriptor, CertificateKindId, Decorations, DomainFactsHook,
    FactSlotDescriptor, FactSlotId, FunctionDescriptor, FunctionId,
};

use super::{
    Checker, FIRST_ASSIGNED_FUNCTION, FunctionEntry, Implementation, OperationEntry, OperationId,
    PropertyKey, PropertyValue, RegistrationError, Registry,
};

/// Source of [`Registry::id`] values; starts at 1 so 0 never names a registry.
static NEXT_REGISTRY_ID: AtomicU64 = AtomicU64::new(1);

/// Collects every crate's contributions at startup.
///
/// Each crate above the kernel exports
/// `pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError>`,
/// and the `cedar` crate calls them all, then [`RegistryBuilder::finish`].
#[derive(Default)]
pub struct RegistryBuilder {
    builtins: Vec<Option<FunctionDescriptor>>,
    assigned: Vec<FunctionDescriptor>,
    function_index: HashMap<(String, Decorations), FunctionId>,
    operations: BTreeMap<String, Implementation>,
    checkers: BTreeMap<String, Vec<Checker>>,
    optional_checkers: BTreeMap<String, Vec<Checker>>,
    cacheable: BTreeSet<String>,
    fact_slots: Vec<FactSlotDescriptor>,
    domain_facts: Option<DomainFactsHook>,
    property_keys: BTreeMap<String, PropertyKey>,
    property_key_names: Vec<String>,
    properties: BTreeMap<(FunctionId, PropertyKey), PropertyValue>,
    certificate_kinds: Vec<CertificateKindDescriptor>,
}

impl RegistryBuilder {
    pub fn new() -> RegistryBuilder {
        RegistryBuilder::default()
    }

    fn claim_name(
        &mut self,
        descriptor: &FunctionDescriptor,
        id: FunctionId,
    ) -> Result<(), RegistrationError> {
        let key = (descriptor.name.clone(), descriptor.decorations.clone());
        if self.function_index.contains_key(&key) {
            return Err(RegistrationError::DuplicateFunction(
                descriptor.name.clone(),
            ));
        }
        self.function_index.insert(key, id);
        Ok(())
    }

    /// Registers a function with a fixed identifier.
    pub fn builtin_function(
        &mut self,
        builtin: BuiltinFunction,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        let id = builtin.id();
        let index = id.0 as usize;
        if self.builtins.get(index).is_some_and(Option::is_some) {
            return Err(RegistrationError::DuplicateFunction(descriptor.name));
        }
        self.claim_name(&descriptor, id)?;
        if self.builtins.len() <= index {
            self.builtins.resize_with(index + 1, || None);
        }
        self.builtins[index] = Some(descriptor);
        Ok(id)
    }

    /// Registers a function and assigns it an identifier.
    pub fn function(
        &mut self,
        descriptor: FunctionDescriptor,
    ) -> Result<FunctionId, RegistrationError> {
        let id = FunctionId(FIRST_ASSIGNED_FUNCTION + self.assigned.len() as u32);
        self.claim_name(&descriptor, id)?;
        self.assigned.push(descriptor);
        Ok(id)
    }

    /// Registers the implementation of a declared operation, by exact name.
    pub fn operation(
        &mut self,
        name: &str,
        implementation: Implementation,
    ) -> Result<(), RegistrationError> {
        if self.operations.contains_key(name) {
            return Err(RegistrationError::DuplicateOperation(name.to_string()));
        }
        self.operations.insert(name.to_string(), implementation);
        Ok(())
    }

    /// Adds an independent checker for an operation (several are allowed).
    /// The operation must be implemented by the time [`finish`](Self::finish)
    /// runs.
    pub fn checker(&mut self, operation: &str, checker: Checker) -> Result<(), RegistrationError> {
        self.checkers
            .entry(operation.to_string())
            .or_default()
            .push(checker);
        Ok(())
    }

    /// Adds a checker for an operation that another area may or may not
    /// register: it is kept if the operation is implemented by the time
    /// [`finish`](Self::finish) runs and dropped otherwise. A checker area
    /// uses this so that registries without that area still build.
    pub fn checker_if_registered(&mut self, operation: &str, checker: Checker) {
        self.optional_checkers
            .entry(operation.to_string())
            .or_default()
            .push(checker);
    }

    /// Marks a declared operation as cacheable: its calls may be answered
    /// from a result cache. The operation must be implemented by the time
    /// [`finish`](Self::finish) runs.
    pub fn cacheable(&mut self, operation: &str) {
        self.cacheable.insert(operation.to_string());
    }

    pub fn fact_slot(
        &mut self,
        descriptor: FactSlotDescriptor,
    ) -> Result<FactSlotId, RegistrationError> {
        if self
            .fact_slots
            .iter()
            .any(|slot| slot.name == descriptor.name)
        {
            return Err(RegistrationError::DuplicateFactSlot(descriptor.name));
        }
        let id = FactSlotId(self.fact_slots.len() as u16);
        self.fact_slots.push(descriptor);
        Ok(id)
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

    /// Returns the key for a property name, creating it if needed.
    pub fn property_key(&mut self, name: &str) -> PropertyKey {
        if let Some(key) = self.property_keys.get(name) {
            return *key;
        }
        let key = PropertyKey(self.property_key_names.len() as u32);
        self.property_keys.insert(name.to_string(), key);
        self.property_key_names.push(name.to_string());
        key
    }

    pub fn function_property(
        &mut self,
        function: FunctionId,
        key: PropertyKey,
        value: PropertyValue,
    ) -> Result<(), RegistrationError> {
        if self.properties.contains_key(&(function, key)) {
            let function = self.function_name(function);
            let key = self
                .property_key_names
                .get(key.0 as usize)
                .cloned()
                .unwrap_or_default();
            return Err(RegistrationError::DuplicateProperty { function, key });
        }
        self.properties.insert((function, key), value);
        Ok(())
    }

    fn function_name(&self, id: FunctionId) -> String {
        let descriptor = if id.0 >= FIRST_ASSIGNED_FUNCTION {
            self.assigned.get((id.0 - FIRST_ASSIGNED_FUNCTION) as usize)
        } else {
            self.builtins.get(id.0 as usize).and_then(Option::as_ref)
        };
        descriptor.map_or_else(|| format!("function #{}", id.0), |d| d.name.clone())
    }

    pub fn certificate_kind(
        &mut self,
        descriptor: CertificateKindDescriptor,
    ) -> Result<CertificateKindId, RegistrationError> {
        if self
            .certificate_kinds
            .iter()
            .any(|kind| kind.name == descriptor.name)
        {
            return Err(RegistrationError::DuplicateCertificateKind(descriptor.name));
        }
        let id = CertificateKindId(self.certificate_kinds.len() as u16);
        self.certificate_kinds.push(descriptor);
        Ok(id)
    }

    /// Freezes the registry. Fails unless every declared operation has
    /// exactly one implementation and every implementation was declared.
    /// Problems are reported in name order, unimplemented ones first.
    pub fn finish(self, declared_operations: &[&str]) -> Result<Registry, RegistrationError> {
        let declared: BTreeSet<&str> = declared_operations.iter().copied().collect();
        if let Some(name) = declared
            .iter()
            .find(|name| !self.operations.contains_key(**name))
        {
            return Err(RegistrationError::Unimplemented(name.to_string()));
        }
        if let Some(name) = self
            .operations
            .keys()
            .find(|name| !declared.contains(name.as_str()))
        {
            return Err(RegistrationError::Undeclared(name.clone()));
        }
        if let Some(name) = self
            .checkers
            .keys()
            .find(|name| !self.operations.contains_key(*name))
        {
            return Err(RegistrationError::UnknownOperation(name.clone()));
        }
        if let Some(name) = self
            .cacheable
            .iter()
            .find(|name| !self.operations.contains_key(*name))
        {
            return Err(RegistrationError::UnknownOperation(name.clone()));
        }
        let cacheable = self.cacheable;
        let mut checkers = self.checkers;
        for (name, optional) in self.optional_checkers {
            if self.operations.contains_key(&name) {
                checkers.entry(name).or_default().extend(optional);
            }
        }
        let operations: Vec<OperationEntry> = self
            .operations
            .into_iter()
            .map(|(name, implementation)| {
                let checkers = checkers.remove(&name).unwrap_or_default();
                OperationEntry {
                    cacheable: cacheable.contains(&name),
                    name,
                    implementation,
                    checkers,
                }
            })
            .collect();
        let operation_index = operations
            .iter()
            .enumerate()
            .map(|(index, entry)| (entry.name.clone(), OperationId(index as u32)))
            .collect();
        let entry = |descriptor: FunctionDescriptor| {
            let hash = function_hash(&descriptor.name, &descriptor.decorations);
            FunctionEntry {
                hash,
                call_prefix: call_prefix(hash),
                descriptor,
            }
        };
        Ok(Registry {
            id: NEXT_REGISTRY_ID.fetch_add(1, Ordering::Relaxed),
            builtins: self.builtins.into_iter().map(|d| d.map(entry)).collect(),
            assigned: self.assigned.into_iter().map(entry).collect(),
            function_index: self.function_index,
            operations,
            operation_index,
            fact_slot_index: self
                .fact_slots
                .iter()
                .enumerate()
                .map(|(index, slot)| (slot.name.clone(), FactSlotId(index as u16)))
                .collect(),
            fact_slots: self.fact_slots,
            domain_facts: self.domain_facts,
            property_key_index: self.property_keys.into_iter().collect(),
            properties: self.properties.into_iter().collect(),
            certificate_kind_index: self
                .certificate_kinds
                .iter()
                .enumerate()
                .map(|(index, kind)| (kind.name.clone(), CertificateKindId(index as u16)))
                .collect(),
            certificate_kinds: self.certificate_kinds,
        })
    }
}
