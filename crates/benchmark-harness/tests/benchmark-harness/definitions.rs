use std::collections::BTreeMap;

use cedar_benchmark_harness::definitions::{self, Blocked, Definitions, Expected, fnv1a64_hash};
use cedar_benchmark_harness::runner::{check_programs, reference_net, repository_root};

#[test]
#[ignore = "slow: parses every file under benchmarks/ (about 10 ms)"]
fn the_repository_definitions_load() {
    // That each has a program is checked by every `just bench` run (the
    // programs link the engine; this crate does not).
    let _test = cedar_test_support::start();
    let definitions = definitions::load(&repository_root()).unwrap();
    assert!(!definitions.workloads.is_empty());
    for workload in &definitions.workloads {
        assert!(
            !workload.references.is_empty(),
            "{} has no references",
            workload.id
        );
        for (system, reference) in &workload.references {
            let floor = definitions.reference_runs[&reference.run].floor_instructions;
            let expected = reference
                .instructions
                .map(|count| count.saturating_sub(floor));
            assert_eq!(reference_net(&definitions, workload, system), expected);
        }
    }
}

#[test]
fn definitions_and_programs_must_match_one_to_one() {
    let _test = cedar_test_support::start();
    let workload = |id: &str| {
        definitions::parse_workload(&serde_json::json!({
            "id": id,
            "title": "x + y",
            "source": {"kind": "test", "pointer": "here", "license": "MIT", "redistributable": true},
            "program": {"language": "rust", "function": "f"},
            "expected": {"text": "x + y"},
        }), std::path::Path::new("test.json")).unwrap()
    };
    let definitions = Definitions {
        workloads: vec![workload("a"), workload("b")],
        ..Definitions::default()
    };
    let ids = |ids: &[&str]| ids.iter().map(|id| id.to_string()).collect::<Vec<_>>();
    check_programs(&definitions, &ids(&["b", "a"])).unwrap();
    let missing = check_programs(&definitions, &ids(&["a"])).unwrap_err();
    assert!(missing.contains("without a program"), "{missing}");
    let extra = check_programs(&definitions, &ids(&["a", "b", "c"])).unwrap_err();
    assert!(extra.contains("without a definition"), "{extra}");
    let twice = check_programs(&definitions, &ids(&["a", "b", "a"])).unwrap_err();
    assert!(twice.contains("twice"), "{twice}");
}

#[test]
fn short_results_are_stored_as_text_and_long_ones_as_a_digest() {
    let _test = cedar_test_support::start();
    assert_eq!(Expected::of("x + y"), Expected::Text("x + y".to_string()));
    let long = "x + ".repeat(100);
    let expected = Expected::of(&long);
    assert!(matches!(expected, Expected::Digest { length: 400, .. }));
    assert!(expected.matches(&long));
    let mut changed = long.clone();
    changed.replace_range(10..11, "y");
    assert!(!expected.matches(&changed));
}

#[test]
fn the_digest_is_fnv1a_64() {
    let _test = cedar_test_support::start();
    // Published FNV-1a 64-bit test vectors.
    assert_eq!(fnv1a64_hash(b""), 0xcbf2_9ce4_8422_2325);
    assert_eq!(fnv1a64_hash(b"a"), 0xaf63_dc4c_8601_ec8c);
}

#[test]
fn a_blocked_item_must_name_a_known_area_and_not_be_a_workload() {
    let _test = cedar_test_support::start();
    let mut definitions = Definitions {
        areas: BTreeMap::from([("algebra".to_string(), "expand".to_string())]),
        ..Definitions::default()
    };
    definitions.validate().unwrap();
    definitions.blocked.push(Blocked {
        id: "workload".to_string(),
        source: "test".to_string(),
        pointer: "test".to_string(),
        blocked_on: vec!["algebra".to_string()],
    });
    definitions.validate().unwrap();
    definitions.workloads.push(definitions::parse_workload(&serde_json::json!({
        "id": "workload",
        "title": "x + y",
        "source": {"kind": "test", "pointer": "here", "license": "MIT", "redistributable": true},
        "program": {"language": "rust", "function": "f"},
        "expected": {"text": "x + y"},
    }), std::path::Path::new("test.json")).unwrap());
    assert!(
        definitions
            .validate()
            .unwrap_err()
            .contains("both a workload and blocked")
    );
    definitions.workloads.clear();
    definitions.blocked.push(Blocked {
        id: "new".to_string(),
        source: "test".to_string(),
        pointer: "test".to_string(),
        blocked_on: vec!["algebrq".to_string()],
    });
    assert!(definitions.validate().unwrap_err().contains("unknown area"));
}
