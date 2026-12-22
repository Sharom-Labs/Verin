use verin_kernel::*;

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

fn required_early(_: &Ctx<'_>, _: &[Value], _: &Value) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Unsupported)
}

fn required_late(_: &Ctx<'_>, _: &[Value], _: &Value) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Unsupported)
}

fn optional_early(_: &Ctx<'_>, _: &[Value], _: &Value) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Unsupported)
}

fn optional_late(_: &Ctx<'_>, _: &[Value], _: &Value) -> Result<EvidenceLevel, Error> {
    Ok(EvidenceLevel::Unsupported)
}

#[test]
fn checkers_and_marks_may_come_before_their_operation() {
    let mut b = RegistryBuilder::new();
    b.checker_if_registered("late", optional_early);
    b.checker("late", required_early).unwrap();
    b.cacheable("late");
    b.operation("early", nothing).unwrap();
    b.operation("late", nothing).unwrap();
    b.checker_if_registered("late", optional_late);
    b.checker("late", required_late).unwrap();
    b.checker_if_registered("never", optional_late);
    let registry = b.finish(&["late", "early"]).unwrap();
    let late = registry.operation("late").unwrap();
    assert!(registry.is_cacheable(late));
    // Required checkers first, then optional ones, each in registration order.
    let expected: [Checker; 4] = [required_early, required_late, optional_early, optional_late];
    let checkers = registry.checkers(late);
    assert_eq!(checkers.len(), expected.len());
    for (checker, expected) in checkers.iter().zip(expected) {
        assert!(std::ptr::fn_addr_eq(*checker, expected));
    }
    let early = registry.operation("early").unwrap();
    assert!(registry.checkers(early).is_empty());
    assert!(!registry.is_cacheable(early));
}

#[test]
fn problems_are_reported_by_kind_then_in_name_order() {
    let build = |declared: &[&str]| {
        let mut b = RegistryBuilder::new();
        b.operation("d", nothing).unwrap();
        b.operation("c", nothing).unwrap();
        b.checker("y", unsupported).unwrap();
        b.checker("x", unsupported).unwrap();
        b.checker_if_registered("w", unsupported);
        b.cacheable("a");
        b.finish(declared)
    };
    let error = |name: &str| name.to_string();
    assert_eq!(
        build(&["d", "f", "e", "c"]).err(),
        Some(RegistrationError::Unimplemented(error("e")))
    );
    assert_eq!(
        build(&[]).err(),
        Some(RegistrationError::Undeclared(error("c")))
    );
    // Checkers come before cacheable marks, whatever their names.
    assert_eq!(
        build(&["c", "d"]).err(),
        Some(RegistrationError::UnknownOperation(error("x")))
    );
}

#[test]
fn every_one_of_many_names_is_found() {
    let mut b = builder();
    let count = 100;
    let mut functions = Vec::new();
    for index in 0..count {
        let name = format!("function{index}");
        functions.push(b.function(plain(&name)).unwrap());
        let primed = FunctionDescriptor {
            decorations: Decorations {
                primes: 1,
                ..Decorations::default()
            },
            ..plain(&name)
        };
        b.function(primed).unwrap();
        b.operation(&format!("operation{index}"), nothing).unwrap();
        let key = b.property_key(&format!("key{}", index % 7));
        b.function_property(functions[index], key, PropertyValue::Flag(index % 2 == 0))
            .unwrap();
    }
    assert!(matches!(
        b.function(plain("function42")),
        Err(RegistrationError::DuplicateFunction(_))
    ));
    let operations: Vec<String> = (0..count)
        .map(|index| format!("operation{index}"))
        .collect();
    let mut declared: Vec<&str> = DECLARED.to_vec();
    declared.extend(operations.iter().map(String::as_str));
    let registry = b.finish(&declared).unwrap();
    let primed = Decorations {
        primes: 1,
        ..Decorations::default()
    };
    for (index, id) in functions.iter().enumerate() {
        let name = format!("function{index}");
        assert_eq!(registry.function(&name), Some(*id));
        let other = registry.decorated_function(&name, &primed).unwrap();
        assert_ne!(other, *id);
        assert_eq!(registry.function_descriptor(other).unwrap().name, name);
        let key = registry.property_key(&format!("key{}", index % 7)).unwrap();
        assert!(matches!(
            registry.property(*id, key),
            Some(PropertyValue::Flag(flag)) if *flag == (index % 2 == 0)
        ));
        assert!(registry.property(other, key).is_none());
    }
    assert_eq!(registry.function("function100"), None);
    // Identifiers follow name order.
    let mut sorted = declared.clone();
    sorted.sort_unstable();
    for (position, name) in sorted.iter().enumerate() {
        let id = registry.operation(name).unwrap();
        assert_eq!(registry.operation_name(id), *name);
        if let Some(next) = sorted.get(position + 1) {
            assert!(id < registry.operation(next).unwrap());
        }
    }
    assert_eq!(registry.operation("operation100"), None);
}

#[test]
fn notation_catalogue_does_not_change_surface_fingerprints() {
    // A cache keyed by the declared surface must not invalidate merely
    // because an eager plug-in moved a constructor into immutable data.
    static ROWS: [StaticNotation; 1] = [StaticNotation::new("form", 1, nothing, |_| {
        static PROPERTIES: &[(&str, PropertyValue)] = &[("total", PropertyValue::Flag(true))];
        NotationMetadata {
            construct: None,
            facts: None,
            properties: PROPERTIES,
        }
    })];
    const CATALOGUE: StaticNotations = StaticNotations::new(&ROWS);
    let build = |catalogue| {
        let mut b = RegistryBuilder::new();
        let total = b.property_key("total");
        b.operation("another", nothing).unwrap();
        if catalogue {
            b.static_notations(CATALOGUE).unwrap();
        } else {
            let mut descriptor = plain("form");
            descriptor.arity = Some(1);
            let form = b.function(descriptor).unwrap();
            b.operation("form", nothing).unwrap();
            b.function_property(form, total, PropertyValue::Flag(true))
                .unwrap();
        }
        b.finish(&["form", "another"]).unwrap()
    };
    assert_eq!(build(true).fingerprint(), build(false).fingerprint());
}

#[test]
fn independent_catalogues_preserve_the_head_and_operation_namespaces() {
    static HEADS: [StaticNotation; 1] = [StaticNotation::head("form", 1)];
    static OPERATIONS: [StaticNotation; 2] = [
        StaticNotation::operation("form", nothing, 0),
        StaticNotation::operation("query", nothing, 1),
    ];
    let build = |head_first| {
        let mut builder = RegistryBuilder::new();
        let (first, second) = if head_first {
            (&HEADS[..], &OPERATIONS[..])
        } else {
            (&OPERATIONS[..], &HEADS[..])
        };
        builder
            .static_notations(StaticNotations::new(first))
            .unwrap();
        builder
            .static_notations(StaticNotations::new(second))
            .unwrap();
        builder.finish(&["query", "form"]).unwrap()
    };
    let registry = build(true);
    let form = registry.function("form").unwrap();
    assert_eq!(registry.function_descriptor(form).unwrap().arity, Some(1));
    assert!(registry.function("query").is_none());
    for name in ["form", "query"] {
        assert_eq!(
            registry.operation_name(registry.operation(name).unwrap()),
            name
        );
    }
    assert_eq!(registry.fingerprint(), build(false).fingerprint());
}

#[test]
fn registrations_across_several_catalogues_reject_duplicate_names_in_their_namespace() {
    static BOTH: [StaticNotation; 1] =
        [
            StaticNotation::new("form", 1, nothing, |_| NotationMetadata {
                construct: None,
                facts: None,
                properties: &[],
            })
            .with_variable_arity(),
        ];
    static HEAD: [StaticNotation; 1] = [StaticNotation::head("form", 1)];
    static OPERATION: [StaticNotation; 1] = [StaticNotation::operation("form", nothing, 0)];
    static OTHER: [[StaticNotation; 1]; 5] = [
        [StaticNotation::head("z", 1)],
        [StaticNotation::head("a", 1)],
        [StaticNotation::head("x", 1)],
        [StaticNotation::head("b", 1)],
        [StaticNotation::head("y", 1)],
    ];
    let build = |duplicate| {
        let mut builder = RegistryBuilder::new();
        builder
            .static_notations(StaticNotations::new(&BOTH))
            .unwrap();
        for catalogue in &OTHER {
            builder
                .static_notations(StaticNotations::new(catalogue))
                .unwrap();
        }
        if let Some(duplicate) = duplicate {
            builder
                .static_notations(StaticNotations::new(duplicate))
                .unwrap();
        }
        builder.finish(&["form"])
    };
    let registry = build(None).unwrap();
    let head = registry.function("form").unwrap();
    assert_eq!(registry.function_descriptor(head).unwrap().arity, None);
    assert_eq!(
        registry.operation_name(registry.operation("form").unwrap()),
        "form"
    );
    for name in ["a", "b", "x", "y", "z"] {
        assert!(registry.function(name).is_some());
        assert!(registry.operation(name).is_none());
    }
    assert!(
        matches!(build(Some(&HEAD)), Err(RegistrationError::DuplicateFunction(name)) if name == "form")
    );
    assert!(
        matches!(build(Some(&OPERATION)), Err(RegistrationError::DuplicateOperation(name)) if name == "form")
    );
}

#[test]
fn a_catalogue_never_supplies_an_operation_from_another_registry() {
    static HEAD: [StaticNotation; 1] = [StaticNotation::head("form", 1)];
    static FIRST: [StaticNotation; 1] = [StaticNotation::operation("first", nothing, 0)];
    static SECOND: [StaticNotation; 1] = [StaticNotation::operation("second", nothing, 0)];
    let build = |catalogue, name| {
        let mut b = RegistryBuilder::new();
        b.static_notations(StaticNotations::new(&HEAD)).unwrap();
        b.static_notations(StaticNotations::new(catalogue)).unwrap();
        b.finish(&[name]).unwrap()
    };
    for (registry, name, absent) in [
        (build(&FIRST, "first"), "first", "second"),
        (build(&SECOND, "second"), "second", "first"),
        (build(&FIRST, "first"), "first", "second"),
    ] {
        assert_eq!(
            registry.operation_name(registry.operation(name).unwrap()),
            name
        );
        assert_eq!(registry.operation(absent), None);
        assert!(registry.function("form").is_some());
    }
}

#[test]
fn a_catalogue_must_be_sorted_and_unique_before_a_registry_can_use_it() {
    let _test = verin_test_support::start();
    static UNSORTED: [StaticNotation; 2] = [
        StaticNotation::head("second", 1),
        StaticNotation::head("first", 1),
    ];
    static DUPLICATE: [StaticNotation; 2] = [
        StaticNotation::head("same", 1),
        StaticNotation::head("same", 2),
    ];
    for (rows, expected) in [
        (&UNSORTED, RegistrationError::UnsortedStaticNotations),
        (&DUPLICATE, RegistrationError::DuplicateStaticNotations),
    ] {
        let mut builder = RegistryBuilder::new();
        builder
            .static_notations(StaticNotations::new(rows))
            .unwrap();
        assert_eq!(builder.finish(&[]).err(), Some(expected));
    }
}

#[test]
fn fixed_and_fresh_catalogues_find_the_same_names() {
    // Names cover every tail length of the chunked hash and include UTF-8.
    static ROWS: [StaticNotation; 9] = [
        StaticNotation::operation("a", nothing, 0),
        StaticNotation::operation("ab", nothing, 0),
        StaticNotation::operation("abc", nothing, 0),
        StaticNotation::operation("abcd", nothing, 0),
        StaticNotation::operation("abcde", nothing, 0),
        StaticNotation::operation("abcdef", nothing, 0),
        StaticNotation::operation("abcdefg", nothing, 0),
        StaticNotation::operation("abcdefgh", nothing, 0),
        StaticNotation::operation("λambda_long", nothing, 0),
    ];
    static HEAD: [StaticNotation; 1] = [StaticNotation::head("abcdefgh", 1)];
    const TABLES: &[StaticNotations] = &[StaticNotations::new(&ROWS), StaticNotations::new(&HEAD)];
    static INDEX: verin_kernel::StaticCatalogueIndex<10, 32> =
        verin_kernel::StaticCatalogueIndex::new(&[TABLES]);
    let _test = verin_test_support::start();
    let builder = || {
        let mut builder = RegistryBuilder::new();
        for &table in TABLES {
            builder.static_notations(table).unwrap();
        }
        builder
    };
    let names = [
        "a",
        "ab",
        "abc",
        "abcd",
        "abcde",
        "abcdef",
        "abcdefg",
        "abcdefgh",
        "λambda_long",
    ];
    // Recomputes the entire set of slots using runtime hashes. A matching
    // lookup alone could miss an error if probing happened to find the row.
    builder().validate_static_index(&INDEX).unwrap();
    let checked = builder().finish(&names).unwrap();
    let fixed = builder().finish_prevalidated(&INDEX).unwrap();
    for name in names.into_iter().chain(["", "abcdefghi", "λambda"]) {
        let operation = fixed.operation(name);
        assert_eq!(operation, checked.operation(name));
        if let Some(id) = operation {
            assert_eq!(fixed.operation_name(id), name);
        }
        let head = fixed.function(name);
        assert_eq!(head, checked.function(name));
        if let Some(id) = head {
            assert_eq!(fixed.function_descriptor(id).unwrap().name, name);
        }
    }
}
