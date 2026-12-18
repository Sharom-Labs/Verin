//! `arsinh` and `arcosh`: real points, every quadrant, the cuts from their
//! sides, near the branch point `1`, and argument radii.

use super::boxes::*;
use crate::*;

const ARSINH: &[Row] = &[
    (
        "arsinh",
        "0.5",
        "0",
        "0.481211825059603447497758913424368423135184334385660519661018",
        "0",
    ),
    (
        "arsinh",
        "-3",
        "0",
        "-1.818446459232066823483698963560708993786253942768121617451744",
        "0",
    ),
    (
        "arsinh",
        "0",
        "2",
        "1.316957896924816708625046347307968444026981971467516479768472",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "arsinh",
        "0",
        "-2",
        "-1.316957896924816708625046347307968444026981971467516479768472",
        "-1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "arsinh",
        "0",
        "0.5",
        "0",
        "0.523598775598298873077107230546583814032861566562517636829157",
    ),
    (
        "arsinh",
        "0.5",
        "0.75",
        "0.606334999887351308436807977516308144864254092741133525450234",
        "0.682203965583432313997227375432835325585928984080375394391090",
    ),
    (
        "arsinh",
        "-0.5",
        "0.75",
        "-0.606334999887351308436807977516308144864254092741133525450234",
        "0.682203965583432313997227375432835325585928984080375394391090",
    ),
    (
        "arsinh",
        "-0.5",
        "-0.75",
        "-0.606334999887351308436807977516308144864254092741133525450234",
        "-0.682203965583432313997227375432835325585928984080375394391090",
    ),
    (
        "arsinh",
        "0.5",
        "-0.75",
        "0.606334999887351308436807977516308144864254092741133525450234",
        "-0.682203965583432313997227375432835325585928984080375394391090",
    ),
];

const ARCOSH: &[Row] = &[
    (
        "arcosh",
        "2",
        "0",
        "1.316957896924816708625046347307968444026981971467516479768472",
        "0",
    ),
    (
        "arcosh",
        "0",
        "0",
        "0",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "arcosh",
        "-2",
        "0",
        "1.316957896924816708625046347307968444026981971467516479768472",
        "3.141592653589793238462643383279502884197169399375105820974945",
    ),
    (
        "arcosh",
        "0.5",
        "0",
        "0",
        "1.047197551196597746154214461093167628065723133125035273658315",
    ),
    (
        "arcosh",
        "0",
        "2",
        "1.443635475178810342493276740273105269405553003156981558983055",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "arcosh",
        "0",
        "-2",
        "1.443635475178810342493276740273105269405553003156981558983055",
        "-1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "arcosh",
        "1.00000095367431640625",
        "0",
        "0.001381067822247581187855720329494895052318129116412849008639",
        "0",
    ),
    (
        "arcosh",
        "0.5",
        "0.75",
        "0.743320426325278466237037614609445583162391522113134792076544",
        "1.172518453256588274719323722709126371617924506176727432095250",
    ),
    (
        "arcosh",
        "-0.5",
        "0.75",
        "0.743320426325278466237037614609445583162391522113134792076544",
        "1.969074200333204963743319660570376512579244893198378388879695",
    ),
    (
        "arcosh",
        "-0.5",
        "-0.75",
        "0.743320426325278466237037614609445583162391522113134792076544",
        "-1.969074200333204963743319660570376512579244893198378388879695",
    ),
    (
        "arcosh",
        "0.5",
        "-0.75",
        "0.743320426325278466237037614609445583162391522113134792076544",
        "-1.172518453256588274719323722709126371617924506176727432095250",
    ),
];

/// Real points and points on the imaginary axis, on both cuts.
#[test]
fn arsinh_axis_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARSINH, &[0, 1, 2, 3, 4], 64);
        Ok(())
    })
}

/// Points in the upper quadrants.
#[test]
fn arsinh_upper_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARSINH, &[5, 6], 64);
        Ok(())
    })
}

/// Points in the lower quadrants.
#[test]
fn arsinh_lower_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARSINH, &[7, 8], 64);
        Ok(())
    })
}

/// Real points above `1`, on the cut, and near `1`.
#[test]
fn arcosh_real_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARCOSH, &[0, 1, 2, 3, 6], 64);
        Ok(())
    })
}

/// Points on the imaginary axis and in the first quadrant.
#[test]
fn arcosh_imaginary_axis() {
    with_ctx(|ctx| {
        check_some(ctx, ARCOSH, &[4, 5, 7], 64);
        Ok(())
    })
}

/// Points in the other quadrants.
#[test]
fn arcosh_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCOSH, &[8, 9, 10], 64);
        Ok(())
    })
}

#[test]
fn arsinh_cuts_take_their_sides() {
    with_ctx(|ctx| {
        // The upper cut takes the value from the right, the lower from the left.
        let right = named(ctx, "arsinh", &[horizontal(ctx, "2", 0, 1)], 64)?;
        assert!(holds(&right.real, ARSINH[2].3) && holds(&right.imaginary, ARSINH[2].4));
        let left = named(ctx, "arsinh", &[horizontal(ctx, "-2", -1, 0)], 64)?;
        assert!(holds(&left.real, ARSINH[3].3) && holds(&left.imaginary, ARSINH[3].4));
        for (value, low, high) in [("2", -1, 0), ("-2", 0, 1), ("2", -1, 1)] {
            let result = named(ctx, "arsinh", &[horizontal(ctx, value, low, high)], 64);
            assert!(is_not_determined(&result), "arsinh({value} i): {result:?}");
        }
        Ok(())
    })
}

#[test]
fn arcosh_cut_takes_values_from_above() {
    with_ctx(|ctx| {
        for (index, value) in [(2, "-2"), (3, "0.5")] {
            let above = named(ctx, "arcosh", &[vertical(ctx, value, 0, 1)], 64)?;
            let (_, _, _, real, imaginary) = ARCOSH[index];
            assert!(holds(&above.real, real) && holds(&above.imaginary, imaginary));
            let result = named(ctx, "arcosh", &[vertical(ctx, value, -1, 0)], 64);
            assert!(is_not_determined(&result), "arcosh({value}): {result:?}");
        }
        // Across the branch point 1 on the real line.
        let across = named(ctx, "arcosh", &[Region::real(interval(ctx, "1", -20))], 64)?;
        assert!(holds(&across.real, ARCOSH[6].3) && holds(&across.real, "0"));
        let one = named(ctx, "arcosh", &[point(ctx, "1", "0")], 64)?;
        assert!(one.real.is_exact() && one.real.midpoint().is_zero());
        Ok(())
    })
}

#[test]
fn radii_widen_arsinh_and_arcosh() {
    with_ctx(|ctx| {
        // arcosh over 1.0625 ± 2^-5 (near 1: the values at both ends).
        let value = named(
            ctx,
            "arcosh",
            &[Region::real(interval(ctx, "1.0625", -5))],
            64,
        )?;
        assert!(holds(
            &value.real,
            "0.249353493842885487851439075410018843027071727873456825299808"
        ));
        assert!(holds(
            &value.real,
            "0.429699218829401787182426098660060949992065450018881741345960"
        ));
        assert!(value.narrower_than(1) && !value.narrower_than(4));
        // arsinh over -3 ± 2^-20: slope 1/√10.
        let value = named(ctx, "arsinh", &[Region::real(interval(ctx, "-3", -20))], 64)?;
        assert!(holds(&value.real, ARSINH[1].3));
        assert!(value.narrower_than(20) && !value.narrower_than(22));
        Ok(())
    })
}

#[test]
fn astronomical_boxes_are_refused() {
    with_ctx(|ctx| {
        // 2^(2^21), and 1 ± 2^-(2^21): ends spelled out in millions of bits.
        let huge = verin_arithmetic::Dyadic::power_of_two(1 << 21);
        let argument = Region::real(verin_arithmetic::Ball::from_dyadic(huge));
        assert!(is_not_determined(&single(ctx, "arcosh", &argument, 64)));
        let fine = Region::real(interval(ctx, "1", -(1 << 21)));
        assert!(is_not_determined(&single(ctx, "arsinh", &fine, 64)));
        // 2^100 is ordinary.
        let large = verin_arithmetic::Dyadic::power_of_two(100);
        let argument = Region::real(verin_arithmetic::Ball::from_dyadic(large));
        let value = single(ctx, "arsinh", &argument, 64)?;
        // log(2^101 + 2^-101 + ...) = 101 log 2 (mpmath).
        assert!(holds(&value.real, "70.007865236554476251140444267275"));
        Ok(())
    })
}
