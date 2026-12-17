use std::sync::Arc;

use cedar::*;

#[test]
fn the_registry_builds() {
    let _test = cedar_test_support::start();
    assert!(cedar::build_registry().is_ok());
}

#[test]
fn the_registry_is_built_once() {
    let _test = cedar_test_support::start();
    assert!(Arc::ptr_eq(&cedar::registry(), &cedar::registry()));
}

#[test]
fn every_declared_operation_resolves_to_its_own_implementation() {
    let _test = cedar_test_support::start();
    let registry = cedar::registry();
    let declared = cedar::declared_operations();
    let mut ids = Vec::new();
    for name in &declared {
        let id = registry
            .operation(name)
            .unwrap_or_else(|| panic!("`{name}` is declared but not implemented"));
        assert_eq!(registry.operation_name(id), *name);
        ids.push(id);
    }
    ids.sort();
    ids.dedup();
    assert_eq!(ids.len(), declared.len());
}

#[test]
fn a_second_implementation_is_rejected() {
    let _test = cedar_test_support::start();
    fn other(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
        Ok(Value::Nothing)
    }
    let mut builder = RegistryBuilder::new();
    builder.operation("simplify", other).unwrap();
    assert_eq!(
        builder.operation("simplify", other),
        Err(RegistrationError::DuplicateOperation("simplify".into()))
    );
}

#[test]
fn every_declared_operation_has_a_signature_for_bindings() {
    let _test = cedar_test_support::start();
    for name in cedar::declared_operations() {
        let signature =
            cedar::operation_signature(name).unwrap_or_else(|| panic!("`{name}` has no signature"));
        assert_eq!(signature.name, name);
    }
    let assume = cedar::operation_signature("assume").unwrap();
    assert_eq!(
        assume.parameters,
        &[ParameterType::Expression, ParameterType::Condition]
    );
    assert!(cedar::operation_signature("simplfy").is_none());
}

#[test]
fn exactly_the_declared_cacheable_operations_are_cacheable() {
    let _test = cedar_test_support::start();
    let registry = cedar::registry();
    let cacheable = cedar::cacheable_operations();
    assert!(cacheable.contains(&"simplify"));
    for name in cedar::declared_operations() {
        let id = registry.operation(name).unwrap();
        assert_eq!(
            registry.is_cacheable(id),
            cacheable.contains(&name),
            "{name}"
        );
    }
}

/// Checking attaches checkers only to operations a registry implements, so a
/// misspelled name would silently drop its checker; the full registry must
/// keep every one.
#[test]
fn every_checked_operation_keeps_its_checker_in_the_full_registry() {
    let _test = cedar_test_support::start();
    let registry = cedar::registry();
    for name in cedar_checking::checked_operations() {
        let id = registry
            .operation(name)
            .unwrap_or_else(|| panic!("checking names `{name}`, which no area implements"));
        assert!(
            !registry.checkers(id).is_empty(),
            "`{name}` lost its checker"
        );
    }
}
