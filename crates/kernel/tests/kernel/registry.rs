use cedar_kernel::*;

use crate::support::*;

fn nothing(_: &Ctx<'_>, _: &[Value]) -> Result<Value, Error> {
    Ok(Value::Nothing)
}

fn unsupported(_: &Ctx<'_>, _: &[Value], _: &Value) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Unsupported)
}

fn plain(name: &str) -> FunctionDescriptor {
    descriptor(name, FunctionProperties::default(), None)
}

#[test]
fn builtins_keep_fixed_identifiers_and_others_get_new_ones() {
    let mut b = builder();
    let sin = b
        .builtin_function(BuiltinFunction::Sin, plain("sin"))
        .unwrap();
    let f = b.function(plain("f")).unwrap();
    let g = b.function(plain("g")).unwrap();
    let registry = b.finish(DECLARED).unwrap();
    assert_eq!(sin, BuiltinFunction::Sin.id());
    assert_eq!(registry.function("sin"), Some(BuiltinFunction::Sin.id()));
    assert_eq!(registry.function("add"), Some(BuiltinFunction::Add.id()));
    assert_ne!(f, g);
    assert_eq!(registry.function("f"), Some(f));
    assert_eq!(registry.function_descriptor(g).unwrap().name, "g");
    assert!(
        registry
            .function_descriptor(BuiltinFunction::Cos.id())
            .is_none()
    );
}

#[test]
fn names_and_builtin_slots_are_taken_once() {
    let mut b = builder();
    assert!(matches!(
        b.function(plain("add")),
        Err(RegistrationError::DuplicateFunction(_))
    ));
    assert!(matches!(
        b.builtin_function(BuiltinFunction::Add, plain("plus")),
        Err(RegistrationError::DuplicateFunction(_))
    ));
    // The same name with different decorations is a different function.
    let primed = FunctionDescriptor {
        decorations: Decorations {
            primes: 1,
            ..Decorations::default()
        },
        ..plain("add")
    };
    assert!(b.function(primed).is_ok());
}

#[test]
fn every_checker_names_an_implemented_operation() {
    let mut b = builder();
    b.checker("test.double", unsupported).unwrap();
    b.checker("test.missing", unsupported).unwrap();
    assert!(matches!(
        b.finish(DECLARED),
        Err(RegistrationError::UnknownOperation(_))
    ));
    let mut b = builder();
    b.checker("test.double", unsupported).unwrap();
    let registry = b.finish(DECLARED).unwrap();
    let double = registry.operation("test.double").unwrap();
    assert_eq!(registry.checkers(double).len(), 1);
}

#[test]
fn slots_kinds_and_properties_are_unique() {
    let mut b = builder();
    let hook: FactSlotHook = |_, _| Ok(None);
    let slot = FactSlotDescriptor {
        name: "test.slot".into(),
        hook,
    };
    b.fact_slot(slot.clone()).unwrap();
    assert!(matches!(
        b.fact_slot(slot),
        Err(RegistrationError::DuplicateFactSlot(_))
    ));
    let kind = CertificateKindDescriptor {
        name: "test.kind".into(),
        format_version: 1,
    };
    b.certificate_kind(kind.clone()).unwrap();
    assert!(matches!(
        b.certificate_kind(kind),
        Err(RegistrationError::DuplicateCertificateKind(_))
    ));
    let key = b.property_key("test.flag");
    assert_eq!(b.property_key("test.flag"), key);
    let add = BuiltinFunction::Add.id();
    b.function_property(add, key, PropertyValue::Flag(true))
        .unwrap();
    let duplicate = b.function_property(add, key, PropertyValue::Flag(false));
    assert_eq!(
        duplicate,
        Err(RegistrationError::DuplicateProperty {
            function: "add".into(),
            key: "test.flag".into()
        })
    );
    let registry = b.finish(DECLARED).unwrap();
    assert!(registry.fact_slot("test.slot").is_some());
    assert!(registry.certificate_kind("test.kind").is_some());
    let key = registry.property_key("test.flag").unwrap();
    assert!(matches!(
        registry.property(add, key),
        Some(PropertyValue::Flag(true))
    ));
}

#[test]
fn operation_identifiers_do_not_depend_on_registration_order() {
    let mut first = RegistryBuilder::new();
    first.operation("b", nothing).unwrap();
    first.operation("a", nothing).unwrap();
    let mut second = RegistryBuilder::new();
    second.operation("a", nothing).unwrap();
    second.operation("b", nothing).unwrap();
    let (first, second) = (
        first.finish(&["a", "b"]).unwrap(),
        second.finish(&["b", "a"]).unwrap(),
    );
    assert_eq!(first.operation("a"), second.operation("a"));
    assert_eq!(first.operation("b"), second.operation("b"));
    assert_ne!(first.id(), second.id());
}

#[test]
fn suggestions_ignore_case_and_skip_distant_names() {
    let registry = registry();
    assert_eq!(
        registry.suggest_operation("Test.Double"),
        vec!["test.double".to_string()]
    );
    assert!(registry.suggest_operation("integrate").is_empty());
}
