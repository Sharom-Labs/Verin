//! `sinh`, `cosh`, `tanh`: real points (small, large), every quadrant, the
//! poles of `tanh`, saturation, and argument radii.

use verin_arithmetic::{Ball, Dyadic, Integer};
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

use super::boxes::*;
use crate::*;

const ROWS: &[Row] = &[
    (
        "sinh",
        "0.5",
        "0",
        "0.521095305493747361622425626411491559105928982611480527946094",
        "0",
    ),
    (
        "sinh",
        "-3",
        "0",
        "-10.017874927409901898974593619465828060178104123182863464405653",
        "0",
    ),
    (
        "sinh",
        "20",
        "0",
        "242582597.704895137953976604051491365359349304394513138988901762358437",
        "0",
    ),
    (
        "sinh",
        "0.5",
        "0.75",
        "0.381279634652178149802983947255653801357558559217228659769679",
        "0.768633564693392754814289016734235678198481962858036296458589",
    ),
    (
        "sinh",
        "-0.5",
        "-3",
        "0.515880442452526771915262809091675020673889759211533481109756",
        "-0.159130585298440012167748306378640963241625070047435511469491",
    ),
    (
        "cosh",
        "0.5",
        "0",
        "1.127625965206380785226225161402672012547847118098667483628986",
        "0",
    ),
    (
        "cosh",
        "-3",
        "0",
        "10.067661995777765841953936035115889836809803715371286679973281",
        "0",
    ),
    (
        "cosh",
        "0.5",
        "0.75",
        "0.825071366994607263464010117700068663546691402432952839698750",
        "0.355198757890738464071882544462182772707524347058151234544310",
    ),
    (
        "cosh",
        "-0.5",
        "-3",
        "-1.116341244526151957002194516878846590596460017638573591578883",
        "0.073536973711236600011785234084958298601976029110799714386224",
    ),
    (
        "tanh",
        "0.5",
        "0",
        "0.462117157260009758502318483643672548730289280330113038552732",
        "0",
    ),
    (
        "tanh",
        "-3",
        "0",
        "-0.995054753686730451331880185255488475097813854700282491823879",
        "0",
    ),
    (
        "tanh",
        "0.5",
        "0.75",
        "0.728211801280472388383756931069788636320188181331100687224555",
        "0.618096394806202169062795053441594505269097256044153851503644",
    ),
    (
        "tanh",
        "-0.5",
        "-3",
        "-0.469469993425885421893654536273651296106477802754880721783125",
        "0.111621050771583444388953497371418677178979706334584571814146",
    ),
    (
        "tanh",
        "0",
        "1",
        "0",
        "1.557407724654902230506974807458360173087250772381520038383947",
    ),
    (
        "sinh",
        "-2",
        "0",
        "-3.626860407847018767668213982801261704886342012321135721310968",
        "0",
    ),
    (
        "cosh",
        "-2",
        "0",
        "3.762195691083631459562213477773746108293973558230711602777643",
        "0",
    ),
    (
        "tanh",
        "-2",
        "0",
        "-0.964027580075816883946413724100923150255029976240934776048264",
        "0",
    ),
];

/// Real points, small and large.
#[test]
fn hyperbolic_real_points() {
    with_ctx(|ctx| {
        check_some(ctx, ROWS, &[0, 1, 2, 5, 6, 9, 10], 61);
        Ok(())
    })
}

#[test]
fn hyperbolic_real_points_at_a_whole_word() {
    with_ctx(|ctx| {
        check_some(ctx, ROWS, &[0, 1, 2, 5, 6, 9, 10], 64);
        Ok(())
    })
}

#[test]
fn closed_hyperbolic_values_at_real_points() {
    with_ctx(|ctx| {
        for &(name, argument, _, value, _) in ROWS.iter().filter(|row| row.2 == "0") {
            let function = ctx.registry().function(name).unwrap();
            let source = ctx.construct(function, &[ctx.rational(decimal(argument))?])?;
            let ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =
                evaluate_closed(ctx, source, 61)?
            else {
                panic!("expected a real enclosure for {name}({argument})");
            };
            assert!(
                holds(&ball, value),
                "{name}({argument}) misses its reference"
            );
        }
        Ok(())
    })
}

/// `sinh` at complex points in two quadrants.
#[test]
fn sinh_complex_points() {
    with_ctx(|ctx| {
        for bits in [61, 64] {
            check_some(ctx, ROWS, &[3, 4], bits);
        }
        Ok(())
    })
}

/// `cosh` at complex points in two quadrants.
#[test]
fn cosh_complex_points() {
    with_ctx(|ctx| {
        for bits in [61, 64] {
            check_some(ctx, ROWS, &[7, 8], bits);
        }
        Ok(())
    })
}

/// Complex points, `i` included.
#[test]
fn tanh_complex_points() {
    with_ctx(|ctx| {
        check_some(ctx, ROWS, &[11, 12, 13], 64);
        Ok(())
    })
}

#[test]
fn tanh_poles_cannot_be_decided() {
    with_ctx(|ctx| {
        // A box around iπ/2 holds the pole.
        let near_pole = Region {
            real: Ball::from_dyadic(Dyadic::ZERO),
            imaginary: Ball::new(
                Dyadic::from_parts(Integer::from_i64(201), -7).unwrap(),
                &Dyadic::power_of_two(-4),
            )
            .unwrap(),
        };
        assert!(is_not_determined(&single(ctx, "tanh", &near_pole, 64)));
        Ok(())
    })
}

#[test]
fn tanh_saturates_for_large_arguments() {
    with_ctx(|ctx| {
        // tanh(±1000) is ±1 within far less than 2^-64, real or not.
        for (value, sign) in [("1000", 1), ("-1000", -1)] {
            let real = named(ctx, "tanh", &[point(ctx, value, "0")], 64)?;
            assert!(holds(&real.real, &sign.to_string()) && real.narrower_than(56));
            let complex = named(ctx, "tanh", &[point(ctx, value, "3")], 64)?;
            assert!(holds(&complex.real, &sign.to_string()) && holds(&complex.imaginary, "0"));
            assert!(complex.narrower_than(56));
        }
        Ok(())
    })
}

#[test]
fn radii_widen_hyperbolic_functions() {
    with_ctx(|ctx| {
        // tanh over 10 ± 2^-10 holds the values at both ends and is about
        // 2^-10 sech²(10) ≈ 2^-36 wide.
        let ball = Region::real(interval(ctx, "10", -10));
        let value = single(ctx, "tanh", &ball, 64)?;
        assert!(holds(
            &value.real,
            "0.999999995869633514516678997991701142411597061318845840788609"
        ));
        assert!(holds(
            &value.real,
            "0.999999995885736287363462270971569093257301621331388805964966"
        ));
        assert!(value.narrower_than(32) && !value.narrower_than(40));
        // sinh over 0.5 ± 2^-20 + 0.75 i.
        let center = point(ctx, "0.5", "0.75");
        let spread = Ball::new(Dyadic::ZERO, &Dyadic::power_of_two(-20)).unwrap();
        let widened = Region {
            real: center.real.add(&spread, 200).unwrap(),
            imaginary: center.imaginary,
        };
        let value = single(ctx, "sinh", &widened, 64)?;
        assert!(holds(&value.real, ROWS[3].3) && holds(&value.imaginary, ROWS[3].4));
        assert!(value.narrower_than(17) && !value.narrower_than(22));
        Ok(())
    })
}
