use cedar_osr::format::compact;
use cedar_osr::format::openmath::write_term;
use cedar_osr::term::Term;
use serde_json::{Value, json};

/// A term from the compact notation.
pub fn term(text: &str) -> Term {
    compact::read_term(text).unwrap()
}

/// An OpenMath JSON rule record, certified over ℝ (theorem `T_real`) and
/// refuted over ℂ unless `complex` says `proved`.
pub fn rule_json(
    id: &str,
    variables: &[&str],
    pattern: &str,
    replacement: &str,
    conditions: &[&str],
    independent: &[(&str, &str)],
) -> Value {
    let pattern = term(pattern);
    let replacement = term(replacement);
    let conditions: Vec<Term> = conditions.iter().map(|c| term(c)).collect();
    let mut symbols = std::collections::BTreeSet::new();
    pattern.symbols(&mut symbols);
    replacement.symbols(&mut symbols);
    conditions.iter().for_each(|c| c.symbols(&mut symbols));
    let record = |domain: &str, carrier: &str, status: &str, certified: bool| {
        let mut r = json!({
            "domain": domain,
            "carrier": {"kind": "OMS", "cd": "setname1", "name": carrier},
            "status": status,
            "certified": certified,
            "mapping_assurance": "reviewed",
            "prover": "lean4",
            "lean_toolchain": "leanprover/lean4:v4.35.0",
            "mathlib_revision": "56a005855ea17e0b0958f73ec801ae140b0a1679",
            "source_digest": format!("sha256:{}", "0".repeat(64)),
            "module": "OSR.Test",
            "axioms": ["propext"],
        });
        if status != "unproved" {
            r["theorem"] = json!(format!("OSR.Test.{id}_{domain}"));
            r["statement"] = json!("…");
        }
        r
    };
    json!({
        "id": id,
        "legacy_id": "test",
        "description": "",
        "variables": variables.iter().map(|v| json!({"kind": "OMV", "name": v})).collect::<Vec<_>>(),
        "independent": independent.iter().map(|(v, of)| json!({"variable": v, "of": of})).collect::<Vec<_>>(),
        "pattern": write_term(&pattern),
        "replacement": write_term(&replacement),
        "conditions": conditions.iter().map(write_term).collect::<Vec<_>>(),
        "orientation": "forward",
        "applicability": "defined_pattern",
        "profiles": ["default"],
        "priority": 10,
        "symbols": symbols.iter().map(|s| s.uri()).collect::<Vec<_>>(),
        "provenance": {"method": "converted", "sources": [{"name": "test", "locator": "test"}]},
        "verification": [record("real", "R", "proved", true), record("complex", "C", "counterexample", false)],
        "findings": [],
    })
}

/// A rule set holding `rules`, in order, as its `default` profile.
pub fn ruleset_json(rules: Vec<Value>) -> Value {
    let mut symbols = std::collections::BTreeSet::new();
    for rule in &rules {
        for uri in rule["symbols"].as_array().unwrap() {
            symbols.insert(uri.as_str().unwrap().to_string());
        }
    }
    let symbols: Vec<Value> = symbols
        .iter()
        .map(|uri| {
            let (cd, name) = uri.rsplit_once('/').unwrap().1.split_once('#').unwrap();
            json!({"cd": cd, "name": name, "uri": uri, "arity": 2, "fragment": "",
                   "interpretations": [{"domain": "real", "lean": "x", "assurance": "reviewed",
                     "definedness": "", "justification": "", "obligations": [], "unresolved": []}]})
        })
        .collect();
    let ids: Vec<Value> = rules.iter().map(|r| r["id"].clone()).collect();
    json!({
        "osr_format": "1.0.0-alpha.1",
        "ruleset": "test",
        "expression_encoding": {"standard": "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)",
                                "cdbase": "http://www.openmath.org/cd"},
        "build": {"generator": "test", "lean_toolchain": "leanprover/lean4:v4.35.0",
                  "mathlib_revision": "56a005855ea17e0b0958f73ec801ae140b0a1679",
                  "source_digest": format!("sha256:{}", "0".repeat(64))},
        "symbols": symbols,
        "profiles": {"default": {"rules": ids}},
        "rules": rules,
    })
}

/// The power rule `∫ x^m = x^(m+1)/(m+1)` where `m ≠ -1`.
pub fn power_rule() -> Value {
    rule_json(
        "integration.power",
        &["x", "m"],
        "calculus1#int(fns1#lambda[$x](arith1#power($x,$m)))",
        "fns1#lambda[$x](arith1#times(arith1#power($x,arith1#plus($m,1)),arith1#power(arith1#plus($m,1),-1)))",
        &["relation1#neq($m,-1)"],
        &[("m", "x")],
    )
}
