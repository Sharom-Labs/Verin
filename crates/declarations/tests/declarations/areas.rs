use verin_declarations::{
    Area, CallStyle, Certification, Claim, LazyForm, Type, operations, validate,
};

#[test]
fn the_seed_is_valid() {
    let _test = verin_test_support::start();
    let problems = validate(&operations());
    assert!(problems.is_empty(), "{problems:#?}");
}

#[test]
fn the_seed_declares_the_first_slice() {
    let _test = verin_test_support::start();
    let names: Vec<&str> = operations()
        .iter()
        .map(|operation| operation.name)
        .collect();
    for expected in ["to_text", "parse", "simplify", "equal_to"] {
        assert!(names.contains(&expected), "{expected} is missing");
    }
}

#[test]
fn each_seed_operation_lives_in_its_area() {
    let _test = verin_test_support::start();
    for operation in operations() {
        let expected = match operation.name {
            "to_text" => Area::Printing,
            "parse" => Area::Parsing,
            "simplify" => Area::Simplification,
            "equal_to" => Area::Conditions,
            _ => continue,
        };
        assert_eq!(operation.area, expected, "{}", operation.name);
    }
}

#[test]
fn parse_is_a_static_method_on_expression() {
    let _test = verin_test_support::start();
    let parse = operations()
        .into_iter()
        .find(|operation| operation.name == "parse")
        .unwrap();
    assert_eq!(
        parse.style,
        CallStyle::Static {
            on: Type::Expression
        }
    );
    assert_eq!(parse.result, Type::Expression);
}

#[test]
fn simplify_has_a_lazy_form_and_a_certificate() {
    let _test = verin_test_support::start();
    let simplify = operations()
        .into_iter()
        .find(|operation| operation.name == "simplify")
        .unwrap();
    assert_eq!(simplify.lazy, LazyForm::Yes);
    assert!(matches!(simplify.claim, Claim::Kind { .. }));
    assert!(matches!(simplify.certificate, Certification::Kind { .. }));
}
