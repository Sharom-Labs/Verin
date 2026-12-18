//! `arcsin` and `arccos`: real points, every quadrant, both cuts from their
//! sides, near the branch points, and argument radii.

use super::boxes::*;
use crate::*;

const ARCSIN: &[Row] = &[
    (
        "arcsin",
        "0.5",
        "0",
        "0.523598775598298873077107230546583814032861566562517636829157",
        "0",
    ),
    (
        "arcsin",
        "-0.75",
        "0",
        "-0.848062078981481008052944338998418080073366213263112642860718",
        "0",
    ),
    (
        "arcsin",
        "2",
        "0",
        "1.570796326794896619231321691639751442098584699687552910487472",
        "-1.316957896924816708625046347307968444026981971467516479768472",
    ),
    (
        "arcsin",
        "-2",
        "0",
        "-1.570796326794896619231321691639751442098584699687552910487472",
        "1.316957896924816708625046347307968444026981971467516479768472",
    ),
    (
        "arcsin",
        "0.5",
        "0.75",
        "0.398277873538308344511997968930625070480660193510825478392222",
        "0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arcsin",
        "-0.5",
        "0.75",
        "-0.398277873538308344511997968930625070480660193510825478392222",
        "0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arcsin",
        "-0.5",
        "-0.75",
        "-0.398277873538308344511997968930625070480660193510825478392222",
        "-0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arcsin",
        "0.5",
        "-0.75",
        "0.398277873538308344511997968930625070480660193510825478392222",
        "-0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arcsin",
        "0.99999904632568359375",
        "0",
        "1.569415258753134202049212853162183975158098993202018643345352",
        "0",
    ),
    (
        "arcsin",
        "1.00000095367431640625",
        "0",
        "1.570796326794896619231321691639751442098584699687552910487472",
        "-0.001381067822247581187855720329494895052318129116412849008639",
    ),
    (
        "arcsin",
        "0",
        "2",
        "0",
        "1.443635475178810342493276740273105269405553003156981558983055",
    ),
];

const ARCCOS: &[Row] = &[
    (
        "arccos",
        "0.5",
        "0",
        "1.047197551196597746154214461093167628065723133125035273658315",
        "0",
    ),
    (
        "arccos",
        "-0.75",
        "0",
        "2.418858405776377627284266030638169522171950912950665553348190",
        "0",
    ),
    (
        "arccos",
        "0.99999904632568359375",
        "0",
        "0.001381068041762417182108838477567466940485706485534267142120",
        "0",
    ),
    (
        "arccos",
        "2",
        "0",
        "0",
        "1.316957896924816708625046347307968444026981971467516479768472",
    ),
    (
        "arccos",
        "-2",
        "0",
        "3.141592653589793238462643383279502884197169399375105820974945",
        "-1.316957896924816708625046347307968444026981971467516479768472",
    ),
    (
        "arccos",
        "0.5",
        "0.75",
        "1.172518453256588274719323722709126371617924506176727432095250",
        "-0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arccos",
        "-0.5",
        "0.75",
        "1.969074200333204963743319660570376512579244893198378388879695",
        "-0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arccos",
        "-0.5",
        "-0.75",
        "1.969074200333204963743319660570376512579244893198378388879695",
        "0.743320426325278466237037614609445583162391522113134792076544",
    ),
    (
        "arccos",
        "0.5",
        "-0.75",
        "1.172518453256588274719323722709126371617924506176727432095250",
        "0.743320426325278466237037614609445583162391522113134792076544",
    ),
];

/// Real points inside and on both cuts.
#[test]
fn arcsin_real_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARCSIN, &[0, 1, 2, 3], 64);
        Ok(())
    })
}

/// Near `1` on both sides, and `2i`.
#[test]
fn arcsin_near_branch_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARCSIN, &[8, 9, 10], 64);
        Ok(())
    })
}

/// Points in the upper quadrants.
#[test]
fn arcsin_upper_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCSIN, &[4, 5], 64);
        Ok(())
    })
}

/// Points in the lower quadrants.
#[test]
fn arcsin_lower_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCSIN, &[6, 7], 64);
        Ok(())
    })
}

/// Real points inside and near `1`.
#[test]
fn arccos_real_points() {
    with_ctx(|ctx| {
        check_some(ctx, ARCCOS, &[0, 1, 2], 64);
        Ok(())
    })
}

/// Real points on both cuts.
#[test]
fn arccos_on_the_cuts() {
    with_ctx(|ctx| {
        check_some(ctx, ARCCOS, &[3, 4], 64);
        Ok(())
    })
}

/// Points in the upper quadrants.
#[test]
fn arccos_upper_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCCOS, &[5, 6], 64);
        Ok(())
    })
}

/// Points in the lower quadrants.
#[test]
fn arccos_lower_quadrants() {
    with_ctx(|ctx| {
        check_some(ctx, ARCCOS, &[7, 8], 64);
        Ok(())
    })
}

#[test]
fn arcsin_cuts_take_their_sides() {
    with_ctx(|ctx| {
        // The right cut takes the value from below, the left from above.
        let below = named(ctx, "arcsin", &[vertical(ctx, "2", -1, 0)], 64)?;
        assert!(holds(&below.real, ARCSIN[2].3) && holds(&below.imaginary, ARCSIN[2].4));
        let above = named(ctx, "arcsin", &[vertical(ctx, "-2", 0, 1)], 64)?;
        assert!(holds(&above.real, ARCSIN[3].3) && holds(&above.imaginary, ARCSIN[3].4));
        for (value, low, high) in [("2", 0, 1), ("2", -1, 1), ("-2", -1, 0), ("-2", -1, 1)] {
            let result = named(ctx, "arcsin", &[vertical(ctx, value, low, high)], 64);
            assert!(is_not_determined(&result), "arcsin({value}): {result:?}");
        }
        Ok(())
    })
}

#[test]
fn arccos_cuts_take_their_sides() {
    with_ctx(|ctx| {
        let below = named(ctx, "arccos", &[vertical(ctx, "2", -1, 0)], 64)?;
        assert!(holds(&below.real, ARCCOS[3].3) && holds(&below.imaginary, ARCCOS[3].4));
        let above = named(ctx, "arccos", &[vertical(ctx, "-2", 0, 1)], 64)?;
        assert!(holds(&above.real, ARCCOS[4].3) && holds(&above.imaginary, ARCCOS[4].4));
        for (value, low, high) in [("2", 0, 1), ("-2", -1, 0)] {
            let result = named(ctx, "arccos", &[vertical(ctx, value, low, high)], 64);
            assert!(is_not_determined(&result), "arccos({value}): {result:?}");
        }
        Ok(())
    })
}

#[test]
fn branch_points_stay_accurate() {
    with_ctx(|ctx| {
        // arccos(1 - 2^-20) ≈ 2^-9.5, relatively accurate; arcsin(±1) = ±π/2,
        // arccos(1) = 0 exactly.
        let near = named(ctx, "arccos", &[point(ctx, ARCCOS[2].1, "0")], 64)?;
        assert!(*near.real.radius() < verin_arithmetic::Dyadic::power_of_two(-10 - 56));
        let one = named(ctx, "arccos", &[point(ctx, "1", "0")], 64)?;
        assert!(one.real.is_exact() && one.real.midpoint().is_zero());
        let top = named(ctx, "arcsin", &[point(ctx, "1", "0")], 64)?;
        assert!(holds(&top.real, ARCSIN[2].3) && top.imaginary.is_exact());
        let bottom = named(ctx, "arcsin", &[point(ctx, "-1", "0")], 64)?;
        assert!(holds(&bottom.real, ARCSIN[3].3));
        // A real ball across 1 is complex on one side, real on the other.
        let across = Region::real(interval(ctx, "1", -20));
        let value = single(ctx, "arcsin", &across, 64)?;
        assert!(holds(&value.real, ARCSIN[8].3) && holds(&value.imaginary, ARCSIN[9].4));
        assert!(holds(&value.imaginary, "0"));
        Ok(())
    })
}

#[test]
fn radii_widen_arcsin_and_arccos() {
    with_ctx(|ctx| {
        // arcsin over 0.5 ± 2^-11 holds the values at both ends.
        let ball = Region::real(interval(ctx, "0.5", -11));
        let value = single(ctx, "arcsin", &ball, 64)?;
        assert!(holds(
            &value.real,
            "0.523035048683686900905387057178088820555058711232336006747652"
        ));
        assert!(holds(
            &value.real,
            "0.524162686047686678875160161367859282024309130303273833204233"
        ));
        assert!(value.narrower_than(8) && !value.narrower_than(11));
        // A wide ball near 1 takes the values at both ends.
        let wide = named(
            ctx,
            "arccos",
            &[Region::real(interval(ctx, "0.96875", -5))],
            64,
        )?;
        assert!(holds(&wide.real, "0") && !holds(&wide.real, ARCCOS[0].3));
        // A complex box holds its corners' values.
        let center = point(ctx, "0.5", "0.75");
        let spread = verin_arithmetic::Ball::new(
            verin_arithmetic::Dyadic::ZERO,
            &verin_arithmetic::Dyadic::power_of_two(-20),
        )
        .unwrap();
        let widened = Region {
            real: center.real.add(&spread, 200).unwrap(),
            imaginary: center.imaginary.add(&spread, 200).unwrap(),
        };
        let value = single(ctx, "arcsin", &widened, 64)?;
        assert!(holds(&value.real, ARCSIN[4].3) && holds(&value.imaginary, ARCSIN[4].4));
        assert!(value.narrower_than(16) && !value.narrower_than(22));
        Ok(())
    })
}

#[test]
fn small_arguments_stay_relative() {
    with_ctx(|ctx| {
        let tiny = verin_arithmetic::Dyadic::power_of_two(-40);
        let argument = Region::real(verin_arithmetic::Ball::from_dyadic(tiny.clone()));
        let limit = verin_arithmetic::Dyadic::power_of_two(-40 - 56);
        for function in ["arcsin", "arctan", "arsinh", "artanh", "sinh", "tanh"] {
            let value = single(ctx, function, &argument, 64)?;
            assert!(*value.real.radius() < limit, "{function}: {value:?}");
            // |f(x) - x| <= |x|³ = 2^-120 for each of them.
            let near = verin_arithmetic::Ball::new(
                tiny.clone(),
                &verin_arithmetic::Dyadic::power_of_two(-120),
            )
            .unwrap();
            assert!(Region::real(near).overlaps(&value), "{function}: {value:?}");
        }
        Ok(())
    })
}
