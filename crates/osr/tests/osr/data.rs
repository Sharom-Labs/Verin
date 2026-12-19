use verin_osr::Domain;
use verin_osr::data;

#[test]
#[ignore = "slow: reads the 3 MB pinned rule file (about 30 ms in debug builds)"]
fn the_pinned_integration_rules_read_and_match_their_header() {
    let (rules, header) = data::integration();
    assert_eq!(
        header["selected"],
        format!("{} of 4155 rules", rules.rules.len())
    );
    let real = rules
        .rules
        .iter()
        .filter(|r| r.is_certified(Domain::Real))
        .count();
    let complex = rules
        .rules
        .iter()
        .filter(|r| r.is_certified(Domain::Complex))
        .count();
    assert_eq!((real, complex), (1859, 442));
    assert!(
        rules
            .rules
            .iter()
            .all(|r| r.is_certified(Domain::Real) || r.is_certified(Domain::Complex))
    );
    assert_eq!(rules.profiles["default"].len(), rules.rules.len());
    assert_eq!(header["osr_format"], verin_osr::format::SUPPORTED_FORMAT);
}

#[test]
#[ignore = "slow: reads the 3 MB pinned rule file (about 30 ms in debug builds)"]
fn the_compiled_index_reads_each_rule_as_the_whole_file_does() {
    let (rules, _) = data::integration();
    let entries = data::integration_entries();
    assert_eq!(entries.len(), rules.rules.len());
    for domain in [Domain::Real, Domain::Complex] {
        let expected: Vec<_> = rules
            .rules
            .iter()
            .enumerate()
            .filter(|(_, rule)| rule.is_certified(domain))
            .map(|(i, _)| i)
            .collect();
        assert_eq!(data::integration_certified(domain), expected);
    }
    for (position, (entry, rule)) in entries.iter().zip(&rules.rules).enumerate() {
        assert_eq!(data::integration_position(&rule.id), Some(position));
        assert_eq!(entry.id, rule.id);
        assert_eq!(entry.rule(), rule);
        for domain in [Domain::Real, Domain::Complex] {
            assert_eq!(entry.is_certified(domain), rule.is_certified(domain));
        }
        let mut symbols = std::collections::BTreeSet::new();
        rule.pattern.symbols(&mut symbols);
        assert!(symbols.iter().all(|s| {
            entry
                .pattern_symbols
                .contains(&(s.cd.as_str(), s.name.as_str()))
        }));
        assert_eq!(entry.pattern_symbols.len(), symbols.len());
    }
}

#[test]
fn the_pinned_extension_proofs_name_pinned_rules_from_the_same_build() {
    let header: std::collections::BTreeMap<&str, &str> = data::fractional::INTEGRATION
        .split("\n\n")
        .next()
        .unwrap()
        .lines()
        .skip(1)
        .filter_map(|line| line.split_once(' '))
        .collect();
    let rules: std::collections::BTreeMap<&str, &str> = data::INTEGRATION
        .split("\n\n")
        .next()
        .unwrap()
        .lines()
        .skip(1)
        .filter_map(|line| line.split_once(' '))
        .collect();
    for key in ["commit", "source_digest", "repository"] {
        assert_eq!(header[key], rules[key], "{key}");
    }
    assert_eq!(header["rules_file_sha256"], rules["file_sha256"]);
    assert_eq!(header["extension"], data::fractional::EXTENSION);
    for domain in [Domain::Real, Domain::Complex] {
        let proofs = data::fractional::integration(domain);
        assert!(!proofs.is_empty());
        for (id, theorem) in proofs {
            assert!(data::integration_position(id).is_some(), "{id}");
            assert!(
                theorem.starts_with("OSR.") && theorem.ends_with(domain.name()),
                "{theorem}"
            );
        }
    }
    // The order-free 1.1.3.4 rules are false for non-integer exponents;
    // their integer-exponent variants carry the extension proofs.
    for r in [27, 28, 29] {
        let free = format!("integration.rubi_1_1_3_4_r{r}_order_free");
        let integer = format!("integration.rubi_1_1_3_4_r{r}_integer_order_free");
        for domain in [Domain::Real, Domain::Complex] {
            assert_eq!(data::fractional::integration_theorem(&free, domain), None);
            assert!(data::fractional::integration_theorem(&integer, domain).is_some());
        }
    }
}
