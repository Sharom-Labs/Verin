use cedar_units::Dimension;

use crate::support::dimension_from;

#[test]
fn packing_keeps_every_exponent() {
    let _test = cedar_test_support::start();
    let force = dimension_from([1, 1, -2, 0, 0, 0, 0]);
    let gaussian_charge = Dimension::base(1)
        .power(1, 2)
        .unwrap()
        .multiply(Dimension::base(0).power(3, 2).unwrap())
        .multiply(Dimension::base(2).power(-1, 1).unwrap());
    for dimension in [Dimension::DIMENSIONLESS, force, gaussian_charge] {
        assert_eq!(
            Dimension::from_fact(dimension.to_fact().unwrap()),
            dimension
        );
    }
    assert_eq!(gaussian_charge.exponent(0), (3, 2));
    assert_eq!(gaussian_charge.exponent(1), (1, 2));
}

#[test]
fn exponents_beyond_the_supported_range_are_refused() {
    let _test = cedar_test_support::start();
    let length = Dimension::base(0);
    assert!(length.power(1, 5).is_none());
    assert!(length.power(22, 1).unwrap().to_fact().is_none());
    assert!(length.power(21, 1).unwrap().to_fact().is_some());
}

#[test]
fn dimensions_print_with_iso_symbols() {
    let _test = cedar_test_support::start();
    let energy = dimension_from([2, 1, -2, 0, 0, 0, 0]);
    assert_eq!(energy.to_string(), "L²·M·T⁻²");
    assert_eq!(
        Dimension::base(0).power(3, 2).unwrap().to_string(),
        "L^(3/2)"
    );
    assert_eq!(Dimension::DIMENSIONLESS.to_string(), "1 (dimensionless)");
}
