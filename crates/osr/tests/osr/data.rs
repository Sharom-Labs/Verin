use cedar_osr::Domain;
use cedar_osr::data;

#[test]
#[ignore = "slow: reads the 3 MB pinned rule file (about 30 ms in debug builds)"]
fn the_pinned_integration_rules_read_and_match_their_header() {
    let (rules, header) = data::integration();
    assert_eq!(
        header["selected"],
        format!("{} of 4096 rules", rules.rules.len())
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
    assert_eq!((real, complex), (1800, 419));
    assert!(
        rules
            .rules
            .iter()
            .all(|r| r.is_certified(Domain::Real) || r.is_certified(Domain::Complex))
    );
    assert_eq!(rules.profiles["default"].len(), rules.rules.len());
    assert_eq!(header["osr_format"], cedar_osr::format::SUPPORTED_FORMAT);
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
