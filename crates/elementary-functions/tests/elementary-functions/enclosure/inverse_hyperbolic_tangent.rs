//! `artanh` and `arctan`: real points, every quadrant, the cuts from their
//! sides, the undefined points, and argument radii.

use super::boxes::*;
use crate::*;

const ARTANH: &[Row] = &[
    (
        "artanh",
        "0.5",
        "0",
        "0.549306144334054845697622618461262852323745278911374725867347",
        "0",
    ),
    (
        "artanh",
        "-0.75",
        "0",
        "-0.972955074527656652552676371721589864818542364790930594229695",
        "0",
    ),
    (
        "artanh",
        "2",
        "0",
        "0.549306144334054845697622618461262852323745278911374725867347",
        "-1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "artanh",
        "-2",
        "0",
        "-0.549306144334054845697622618461262852323745278911374725867347",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "artanh",
        "0.5",
        "0.75",
        "0.310428283077195755334440591376480111003828631288452377240748",
        "0.723220666124067592099983421237940208262707253958874410286179",
    ),
    (
        "artanh",
        "-0.5",
        "0.75",
        "-0.310428283077195755334440591376480111003828631288452377240748",
        "0.723220666124067592099983421237940208262707253958874410286179",
    ),
    (
        "artanh",
        "-0.5",
        "-0.75",
        "-0.310428283077195755334440591376480111003828631288452377240748",
        "-0.723220666124067592099983421237940208262707253958874410286179",
    ),
    (
        "artanh",
        "0.5",
        "-0.75",
        "0.310428283077195755334440591376480111003828631288452377240748",
        "-0.723220666124067592099983421237940208262707253958874410286179",
    ),
];

const ARCTAN: &[Row] = &[
    (
        "arctan",
        "0.5",
        "0",
        "0.463647609000806116214256231461214402028537054286120263810933",
        "0",
    ),
    (
        "arctan",
        "-3",
        "0",
        "-1.249045772398254425829917077281090123077829404129896719054669",
        "0",
    ),
    (
        "arctan",
        "0",
        "2",
        "1.570796326794896619231321691639751442098584699687552910487472",
        "0.549306144334054845697622618461262852323745278911374725867347",
    ),
    (
        "arctan",
        "0",
        "-2",
        "-1.570796326794896619231321691639751442098584699687552910487472",
        "-0.549306144334054845697622618461262852323745278911374725867347",
    ),
    (
        "arctan",
        "0",
        "0.5",
        "0",
        "0.549306144334054845697622618461262852323745278911374725867347",
    ),
    (
        "arctan",
        "0.5",
        "0.75",
        "0.692724188399600927172647865205603398791659130488491858557771",
        "0.590213500279505364885927451450717532708594099660674970283870",
    ),
    (
        "arctan",
        "-0.5",
        "0.75",
        "-0.692724188399600927172647865205603398791659130488491858557771",
        "0.590213500279505364885927451450717532708594099660674970283870",
    ),
    (
        "arctan",
        "-0.5",
        "-0.75",
        "-0.692724188399600927172647865205603398791659130488491858557771",
        "-0.590213500279505364885927451450717532708594099660674970283870",
    ),
    (
        "arctan",
        "3",
        "-4",
        "1.448306995231464542145280451034113536641512650496960876923784",
        "-0.158997191679999174364761036007018781573305474235061470956962",
    ),
];

/// Real points inside and on both cuts.
#[test]
fn artanh_real_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARTANH, &[0, 1, 2, 3], 64);
        Ok(())
    })
}

/// Points in the upper quadrants.
#[test]
fn artanh_upper_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARTANH, &[4, 5], 64);
        Ok(())
    })
}

/// Points in the lower quadrants.
#[test]
fn artanh_lower_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARTANH, &[6, 7], 64);
        Ok(())
    })
}

/// Real points and points on the imaginary axis, on both cuts.
#[test]
fn arctan_axis_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARCTAN, &[0, 1, 2, 3, 4], 64);
        Ok(())
    })
}

/// One point in each quadrant, and a large one.
#[test]
fn arctan_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCTAN, &[5, 6, 7, 8], 64);
        Ok(())
    })
}

#[test]
#[ignore = "slow: principal values at 17,000 bits"]
fn wide_complex_arctan_and_artanh_keep_the_principal_branches() {
    with_ctx(|ctx| {
        // Both half-planes, and a point whose combined angle has a
        // negative real coordinate (the correction must not wrap it).
        check_some(ctx, ARCTAN, &[4, 5, 6, 7, 8], 17_000);
        check_some(ctx, ARTANH, &[4, 6], 17_000);
        Ok(())
    })
}

#[test]
#[ignore = "slow: short-square arctangent and trigonometric round trip at 9,000 bits"]
fn wide_arctangent_round_trips_near_a_short_dyadic_square() {
    use verin_arithmetic::{Ball, Dyadic};

    with_ctx(|ctx| {
        let precision = 9_000;
        let root = single(ctx, "sqrt", &point(ctx, "0.125", "0"), precision + 64)?;
        let perturbation = Dyadic::power_of_two(-((precision - 10) as i64));
        for x in [
            root.real.midpoint().subtract(&perturbation)?,
            root.real.midpoint().add(&perturbation)?.negate(),
        ] {
            let input = Region::real(Ball::from_dyadic(x));
            let angle = single(ctx, "arctan", &input, precision)?;
            assert!(*angle.real.radius() < Dyadic::power_of_two(-(precision as i64)));
            assert!(angle.real.midpoint().abs() < Dyadic::power_of_two(-1));
            let recovered = single(ctx, "tan", &angle, precision)?;
            assert!(recovered.overlaps(&input));
        }
        Ok(())
    });
}

#[test]
fn poles_are_undefined() {
    with_ctx(|ctx| {
        for (function, real, imaginary) in [
            ("artanh", "1", "0"),
            ("artanh", "-1", "0"),
            ("arctan", "0", "1"),
            ("arctan", "0", "-1"),
        ] {
            let result = named(ctx, function, &[point(ctx, real, imaginary)], 64);
            assert!(is_undefined_box(&result), "{function}: {result:?}");
        }
        // A ball around a pole cannot be decided.
        let near = Region::real(interval(ctx, "1", -20));
        assert!(is_not_determined(&single(ctx, "artanh", &near, 64)));
        let near = vertical(ctx, "0", -1, 1);
        let near_i = Region {
            real: near.imaginary,
            imaginary: point(ctx, "1", "0").real,
        };
        assert!(is_not_determined(&single(ctx, "arctan", &near_i, 64)));
        Ok(())
    })
}

#[test]
fn artanh_cuts_take_their_sides() {
    with_ctx(|ctx| {
        // [1, ∞) from below, (-∞, -1] from above.
        let below = named(ctx, "artanh", &[vertical(ctx, "2", -1, 0)], 64)?;
        assert!(holds(&below.real, ARTANH[2].3) && holds(&below.imaginary, ARTANH[2].4));
        let above = named(ctx, "artanh", &[vertical(ctx, "-2", 0, 1)], 64)?;
        assert!(holds(&above.real, ARTANH[3].3) && holds(&above.imaginary, ARTANH[3].4));
        for (value, low, high) in [("2", 0, 1), ("-2", -1, 0), ("2", -1, 1)] {
            let result = named(ctx, "artanh", &[vertical(ctx, value, low, high)], 64);
            assert!(is_not_determined(&result), "artanh({value}): {result:?}");
        }
        Ok(())
    })
}

#[test]
fn arctan_cuts_take_their_sides() {
    with_ctx(|ctx| {
        // The upper cut from the right, the lower from the left.
        let right = named(ctx, "arctan", &[horizontal(ctx, "2", 0, 1)], 64)?;
        assert!(holds(&right.real, ARCTAN[2].3) && holds(&right.imaginary, ARCTAN[2].4));
        let left = named(ctx, "arctan", &[horizontal(ctx, "-2", -1, 0)], 64)?;
        assert!(holds(&left.real, ARCTAN[3].3) && holds(&left.imaginary, ARCTAN[3].4));
        for (value, low, high) in [("2", -1, 0), ("-2", 0, 1)] {
            let result = named(ctx, "arctan", &[horizontal(ctx, value, low, high)], 64);
            assert!(is_not_determined(&result), "arctan({value} i): {result:?}");
        }
        Ok(())
    })
}

#[test]
fn radii_widen_artanh_and_arctan() {
    with_ctx(|ctx| {
        // artanh over 0.875 ± 2^-5 (near 1: the values at both ends).
        let value = named(
            ctx,
            "artanh",
            &[Region::real(interval(ctx, "0.875", -5))],
            64,
        )?;
        assert!(holds(
            &value.real,
            "1.234049765735809538007645520246754992268872717530968403799694"
        ));
        assert!(holds(
            &value.real,
            "1.506130787752600778678071933251544520834095592629255805601345"
        ));
        assert!(value.narrower_than(-1) && !value.narrower_than(3));
        // arctan over -3 ± 2^-20: slope 1/10.
        let value = named(ctx, "arctan", &[Region::real(interval(ctx, "-3", -20))], 64)?;
        assert!(holds(&value.real, ARCTAN[1].3));
        assert!(value.narrower_than(21) && !value.narrower_than(24));
        Ok(())
    })
}
