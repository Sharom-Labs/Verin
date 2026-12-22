use std::{collections::HashSet, sync::Arc};

use verin::*;

#[test]
fn the_registry_builds() {
    let _test = verin_test_support::start();
    assert!(verin::build_registry().is_ok());
}

#[test]
fn the_registry_is_built_once() {
    let _test = verin_test_support::start();
    assert!(Arc::ptr_eq(&verin::registry(), &verin::registry()));
}

#[test]
fn every_declared_operation_resolves_to_its_own_implementation() {
    let _test = verin_test_support::start();
    let registry = verin::registry();
    let declared = verin::declared_operations();
    let mut ids = HashSet::with_capacity(declared.len());
    for name in declared {
        let id = registry
            .operation(name)
            .unwrap_or_else(|| panic!("`{name}` is declared but not implemented"));
        assert_eq!(registry.operation_name(id), name);
        assert!(ids.insert(id), "`{name}` resolves to an already tested ID");
    }
}

#[test]
fn a_second_implementation_is_rejected() {
    let _test = verin_test_support::start();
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
    let _test = verin_test_support::start();
    for name in verin::declared_operations() {
        let signature =
            verin::operation_signature(name).unwrap_or_else(|| panic!("`{name}` has no signature"));
        assert_eq!(signature.name, name);
    }
    let assume = verin::operation_signature("assume").unwrap();
    assert_eq!(
        assume.parameters,
        &[
            ParameterType::Expression,
            ParameterType::Condition,
            ParameterType::Bool
        ]
    );
    assert!(verin::operation_signature("simplfy").is_none());
}

#[test]
fn exactly_the_declared_cacheable_operations_are_cacheable() {
    let _test = verin_test_support::start();
    let registry = verin::registry();
    let mut cacheable = verin::cacheable_operations();
    cacheable.sort_unstable();
    assert!(cacheable.binary_search(&"simplify").is_ok());
    for name in verin::declared_operations() {
        let id = registry.operation(name).unwrap();
        assert_eq!(
            registry.is_cacheable(id),
            cacheable.binary_search(&name).is_ok(),
            "{name}"
        );
    }
}

/// Checking attaches checkers only to operations a registry implements, so a
/// misspelled name would silently drop its checker; the full registry must
/// keep every one.
#[test]
fn every_checked_operation_keeps_its_checker_in_the_full_registry() {
    let _test = verin_test_support::start();
    let registry = verin::registry();
    for name in verin_checking::checked_operations() {
        let id = registry
            .operation(name)
            .unwrap_or_else(|| panic!("checking names `{name}`, which no area implements"));
        assert!(
            !registry.checkers(id).is_empty(),
            "`{name}` lost its checker"
        );
    }
}
