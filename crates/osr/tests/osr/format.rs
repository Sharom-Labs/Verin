use serde_json::json;
use verin_osr::format::compact;
use verin_osr::format::openmath::{read_term, write_term};
use verin_osr::format::ruleset::read_ruleset_value;
use verin_osr::{Domain, Status, Term};

use crate::support::*;

#[test]
fn compact_terms_read_back_exactly() {
    let _test = verin_test_support::start();
    for text in [
        "-12",
        "$x",
        "nums1#pi",
        "arith1#times($a,arith1#power($x,-1))",
        "fns1#lambda[$x](transc1#ln($x))",
        "(calculus1#int(fns1#lambda[$x](transc1#sin($x))))(arith1#plus($c,$x))",
    ] {
        let t = term(text);
        assert_eq!(t.to_string(), text);
        assert_eq!(read_term(&write_term(&t), "$").unwrap(), t, "{text}");
    }
}

#[test]
fn malformed_compact_terms_are_refused() {
    let _test = verin_test_support::start();
    for text in [
        "",
        "$",
        "arith1#times(",
        "times(1)",
        "(arith1#sin($x))($x)",
        "1 2",
    ] {
        assert!(compact::read_term(text).is_err(), "{text:?}");
    }
}

#[test]
fn openmath_outside_the_fragment_is_refused() {
    let _test = verin_test_support::start();
    for value in [
        json!({"kind": "OMF", "float": 1.5}),
        json!({"kind": "OMSTR", "string": "a"}),
        json!({"kind": "OMI", "integer": 1.5}),
        json!({"kind": "OMI", "integer": 18446744073709551615u64}),
        json!({"kind": "OMA", "applicant": {"kind": "OMV", "name": "f"}, "arguments": [{"kind": "OMI", "integer": 1}]}),
        json!({"kind": "OMA", "applicant": {"kind": "OMS", "cd": "transc1", "name": "sin"}, "arguments": []}),
        json!({"kind": "OMBIND", "binder": {"kind": "OMS", "cd": "fns1", "name": "lambda"}, "variables": [], "object": {"kind": "OMI", "integer": 1}}),
        json!({"kind": "OMV", "name": "x", "attributes": {}}),
    ] {
        assert!(read_term(&value, "$").is_err(), "{value}");
    }
}

#[test]
fn a_rule_set_reads_with_its_records() {
    let _test = verin_test_support::start();
    let rules = read_ruleset_value(&ruleset_json(vec![power_rule()])).unwrap();
    let rule = rules.rule("integration.power").unwrap();
    assert_eq!(rule.conditions, vec![term("relation1#neq($m,-1)")]);
    assert!(rule.is_certified(Domain::Real));
    assert!(rule.is_refuted(Domain::Complex));
    assert_eq!(rule.record(Domain::Real).unwrap().status, Status::Proved);
    assert_eq!(
        rule.record(Domain::Real).unwrap().theorem.as_deref(),
        Some("OSR.Test.integration.power_real")
    );
    let (back, _) =
        compact::read_ruleset(&compact::write_ruleset(&rules, &Default::default())).unwrap();
    assert_eq!(back, rules);
}

type Edit = fn(&mut serde_json::Value);

fn refused(edits: &[(&str, Edit)]) {
    let base = ruleset_json(vec![power_rule()]);
    for (what, edit) in edits {
        let mut value = base.clone();
        edit(&mut value);
        assert!(read_ruleset_value(&value).is_err(), "{what}");
    }
}

#[test]
fn invalid_rule_set_files_are_refused() {
    let _test = verin_test_support::start();
    refused(&[
        ("another format version", |v| {
            v["osr_format"] = json!("1.0.0")
        }),
        ("an unknown key", |v| v["extra"] = json!(1)),
        ("an undeclared symbol", |v| v["symbols"] = json!([])),
        ("an unknown profile rule", |v| {
            v["profiles"]["default"]["rules"] = json!(["integration.nothing"])
        }),
    ]);
}

#[test]
fn rules_breaking_the_variable_rules_are_refused() {
    let _test = verin_test_support::start();
    refused(&[
        ("an undeclared variable", |v| {
            v["rules"][0]["variables"] = json!([{"kind": "OMV", "name": "x"}])
        }),
        ("an unbound replacement variable", |v| {
            v["rules"][0]["replacement"] = write_term(&Term::Variable("m".into()));
            v["rules"][0]["pattern"] = write_term(&term("calculus1#int(fns1#lambda[$x]($x))"));
        }),
    ]);
}

#[test]
fn bare_variable_patterns_and_certified_unproved_records_are_refused() {
    let _test = verin_test_support::start();
    refused(&[
        ("a bare variable pattern", |v| {
            v["rules"][0]["pattern"] = json!({"kind": "OMV", "name": "x"})
        }),
        ("a certified unproved record", |v| {
            v["rules"][0]["verification"][1]["certified"] = json!(true)
        }),
    ]);
}
