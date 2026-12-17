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
