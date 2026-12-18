use verin_osr::format::ruleset::read_ruleset_value;
use verin_osr::reference::{Selection, conditions, eligible, rewrite};
use verin_osr::{Domain, RuleSet};

use crate::support::*;

fn rules() -> RuleSet {
    read_ruleset_value(&ruleset_json(vec![
        power_rule(),
        rule_json(
            "trigonometry.pythagorean",
            &["u"],
            "arith1#plus(arith1#power(transc1#sin($u),2),arith1#power(transc1#cos($u),2))",
            "1",
            &[],
            &[],
        ),
    ]))
    .unwrap()
}

fn run(rules: &RuleSet, domain: Domain, input: &str) -> (String, Vec<String>) {
    let selection = Selection {
        domain,
        certified_only: true,
    };
    let eligible = eligible(rules, "default", selection).unwrap();
    let result = rewrite(&term(input), &eligible, domain, 64);
    assert!(!result.exhausted);
    (
        result.term.to_string(),
        result.steps.into_iter().map(|s| s.rule).collect(),
    )
}

#[test]
fn the_power_rule_applies_where_its_condition_is_decided_true() {
    let _test = verin_test_support::start();
    let rules = rules();
    let (result, trace) = run(
        &rules,
        Domain::Real,
        "calculus1#int(fns1#lambda[$t](arith1#power($t,3)))",
    );
    assert_eq!(
        result,
        "fns1#lambda[$t](arith1#times(arith1#power($t,arith1#plus(3,1)),arith1#power(arith1#plus(3,1),-1)))"
    );
    assert_eq!(trace, ["integration.power"]);
    for unchanged in [
        "calculus1#int(fns1#lambda[$t](arith1#power($t,-1)))",
        "calculus1#int(fns1#lambda[$t](arith1#power($t,$m)))",
    ] {
        assert_eq!(
            run(&rules, Domain::Real, unchanged),
            (unchanged.to_string(), vec![])
        );
    }
}

#[test]
fn independence_is_checked_against_the_bound_variable() {
    let _test = verin_test_support::start();
    let input = "calculus1#int(fns1#lambda[$t](arith1#power($t,$t)))";
    assert_eq!(run(&rules(), Domain::Real, input).1, Vec::<String>::new());
}

#[test]
fn refuted_and_conditional_field_rules_are_not_eligible() {
    let _test = verin_test_support::start();
    let rules = rules();
    let complex = Selection {
        domain: Domain::Complex,
        certified_only: false,
    };
    let ids: Vec<&str> = eligible(&rules, "default", complex)
        .unwrap()
        .iter()
        .map(|r| r.id.as_str())
        .collect();
    assert!(ids.is_empty(), "{ids:?}");
}

#[test]
fn rewriting_is_outermost_leftmost_and_syntactic() {
    let _test = verin_test_support::start();
    let rules = rules();
    let input = "arith1#times(arith1#plus(arith1#power(transc1#sin($a),2),arith1#power(transc1#cos($a),2)),arith1#plus(arith1#power(transc1#sin($b),2),arith1#power(transc1#cos($b),2)))";
    let (result, trace) = run(&rules, Domain::Real, input);
    assert_eq!(result, "arith1#times(1,1)");
    assert_eq!(trace.len(), 2);
    // No commutativity: cos² + sin² is not an instance.
    let swapped = "arith1#plus(arith1#power(transc1#cos($a),2),arith1#power(transc1#sin($a),2))";
    assert_eq!(run(&rules, Domain::Real, swapped).1, Vec::<String>::new());
}

#[test]
fn conditions_decide_closed_rational_arithmetic_only() {
    let _test = verin_test_support::start();
    let decide = |text: &str| conditions::decide(&term(text));
    assert_eq!(decide("relation1#neq(3,-1)"), Some(true));
    assert_eq!(
        decide("relation1#eq(arith1#divide(6,4),arith1#times(3,arith1#power(2,-1)))"),
        Some(true)
    );
    assert_eq!(decide("relation1#gt(arith1#unary_minus(1),0)"), Some(false));
    assert_eq!(decide("relation1#geq(2,2)"), Some(true));
    assert_eq!(decide("set1#in(arith1#divide(4,2),setname1#Z)"), Some(true));
    assert_eq!(
        decide("set1#in(arith1#divide(1,2),setname1#Z)"),
        Some(false)
    );
    assert_eq!(
        decide("logic1#or(relation1#eq($m,1),relation1#eq(1,1))"),
        Some(true)
    );
    assert_eq!(
        decide("logic1#or(relation1#eq($m,1),relation1#eq(1,2))"),
        None
    );
    assert_eq!(decide("relation1#neq($m,-1)"), None);
    assert_eq!(decide("relation1#eq(arith1#divide(1,0),1)"), None);
    assert_eq!(decide("relation1#eq(arith1#power(0,-1),1)"), None);
    assert_eq!(
        decide("relation1#eq(arith1#power(4,arith1#divide(1,2)),2)"),
        None
    );
}
