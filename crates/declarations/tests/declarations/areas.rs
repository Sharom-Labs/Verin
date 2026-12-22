use verin_declarations::{
    Area, CallStyle, Certification, Claim, LazyForm, Type, operations, validate,
};

#[test]
fn the_seed_is_valid() {
    let _test = verin_test_support::start();
    let problems = validate(&operations());
    assert!(problems.is_empty(), "{problems:#?}");
}

const SEED_NAMES: [&str; 4] = ["to_text", "parse", "simplify", "equal_to"];

fn check_seeds(mut check: impl FnMut(&str, Area, Area)) {
    let mut seen = [false; SEED_NAMES.len()];
    for operation in operations() {
        let (index, area) = match operation.name {
            "to_text" => (0, Area::Printing),
            "parse" => (1, Area::Parsing),
            "simplify" => (2, Area::Simplification),
            "equal_to" => (3, Area::Conditions),
            _ => continue,
        };
        check(operation.name, operation.area, area);
        seen[index] = true;
        if seen.iter().all(|&found| found) {
            return;
        }
    }
    for (name, found) in SEED_NAMES.into_iter().zip(seen) {
        assert!(found, "{name} is missing");
    }
}

#[test]
fn the_seed_declares_the_first_slice() {
    let _test = verin_test_support::start();
    check_seeds(|_, _, _| {});
}

#[test]
fn each_seed_operation_lives_in_its_area() {
    let _test = verin_test_support::start();
    check_seeds(|name, actual, expected| assert_eq!(actual, expected, "{name}"));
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
