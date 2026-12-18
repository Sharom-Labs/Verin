use verin_declarations::{DefaultValue, Type};

#[test]
fn defaults_must_fit_their_type() {
    let _test = verin_test_support::start();
    assert!(Type::Bool.accepts(DefaultValue::Bool(true)));
    assert!(!Type::Bool.accepts(DefaultValue::Integer(0)));
    assert!(Type::Integer.accepts(DefaultValue::Integer(3)));
    assert!(Type::Text.accepts(DefaultValue::Text("x")));
    assert!(!Type::Expression.accepts(DefaultValue::Nothing));
}

#[test]
fn a_choice_default_must_be_one_of_the_choices() {
    let _test = verin_test_support::start();
    let form = Type::Choice(&["pretty", "latex"]);
    assert!(form.accepts(DefaultValue::Choice("latex")));
    assert!(!form.accepts(DefaultValue::Choice("Latex")));
}

#[test]
fn optional_types_default_to_nothing_or_to_an_inner_value() {
    let _test = verin_test_support::start();
    let optional = Type::Optional(&Type::Choice(&["pretty"]));
    assert!(optional.accepts(DefaultValue::Nothing));
    assert!(optional.accepts(DefaultValue::Choice("pretty")));
    assert!(!optional.accepts(DefaultValue::Bool(false)));
}

#[test]
fn conditions_are_expressions() {
    let _test = verin_test_support::start();
    assert!(Type::Condition.is_expression());
    assert!(Type::Expression.is_expression());
    assert!(!Type::Text.is_expression());
}
