//! Enclosures contain stored high-precision references (60 decimals, from
//! mpmath 1.3 at 70 digits) and are narrow at the requested precision.

mod boxes;
mod constants;
mod error_functions;
mod integrals;

mod hyperbolic;
mod inverse_hyperbolic;
mod inverse_hyperbolic_tangent;
mod inverse_sweep;
mod inverse_trigonometric;
mod point_angle;
mod reference;
mod square_root;
mod wide_inverse;

mod sweep;

use super::*;

/// (function, real argument, imaginary argument, real value, imaginary value).
const REFERENCES: &[(&str, &str, &str, &str, &str)] = &[
    (
        "exp",
        "1",
        "0",
        "2.718281828459045235360287471352662497757247093699959574966968",
        "0",
    ),
    (
        "exp",
        "-30",
        "0",
        "0.000000000000093576229688401746049158322233787067449583226889",
        "0",
    ),
    (
        "sin",
        "1",
        "0",
        "0.841470984807896506652502321630298999622563060798371065672751",
        "0",
    ),
    (
        "cos",
        "1",
        "0",
        "0.540302305868139717400936607442976603732310420617922227670097",
        "0",
    ),
    (
        "tan",
        "1",
        "0",
        "1.557407724654902230506974807458360173087250772381520038383946",
        "0",
    ),
    (
        "log",
        "2",
        "0",
        "0.693147180559945309417232121458176568075500134360255254120680",
        "0",
    ),
    (
        "log",
        "10",
        "0",
        "2.302585092994045684017991454684364207601101488628772976033327",
        "0",
    ),
    (
        "sin",
        "100",
        "0",
        "-0.506365641109758793656557610459785432065032721290657323443392",
        "0",
    ),
    // exp(i) = cos 1 + i sin 1.
    (
        "exp",
        "0",
        "1",
        "0.540302305868139717400936607442976603732310420617922227670097",
        "0.841470984807896506652502321630298999622563060798371065672751",
    ),
    // sin(i) = i sinh 1, cos(i) = cosh 1.
    (
        "sin",
        "0",
        "1",
        "0",
        "1.175201193643801456882381850595600815155717981334095870229565",
    ),
    (
        "cos",
        "0",
        "1",
        "1.543080634815243778477905620757061682601529112365863704737402",
        "0",
    ),
    // log(-1) = πi, log(i) = πi/2, log(-i) = -πi/2.
    (
        "log",
        "-1",
        "0",
        "0",
        "3.141592653589793238462643383279502884197169399375105820974944",
    ),
    (
        "log",
        "0",
        "1",
        "0",
        "1.570796326794896619231321691639751442098584699687552910487472",
    ),
    (
        "log",
        "0",
        "-1",
        "0",
        "-1.570796326794896619231321691639751442098584699687552910487472",
    ),
    // log(-1 + i) = log(2)/2 + 3πi/4.
    (
        "log",
        "-1",
        "1",
        "0.346573590279972654708616060729088284037750067180127627060340",
        "2.356194490192344928846982537459627163147877049531329365731208",
    ),
];

/// The enclosure at `precision` bits meets the reference and is narrower
/// than `2^-(precision - 8)`.
fn check(
    ctx: &Ctx<'_>,
    function: &str,
    arguments: &[Region],
    precision: u64,
    (real, imaginary): (&str, &str),
) {
    let id = ctx.registry().function(function).unwrap();
    let value = enclose(ctx, id, arguments, precision).unwrap();
    let expected = Region {
        real: reference(real),
        imaginary: reference(imaginary),
    };
    assert!(
        value.overlaps(&expected),
        "{function} misses its reference: {value:?}"
    );
    assert!(
        value.narrower_than(precision as i64 - 8),
        "{function} is too wide: {value:?}"
    );
}

#[test]
#[ignore = "slow: fifteen complex enclosures at 128 bits, about 1 ms in test builds"]
fn functions_contain_references() {
    with_ctx(|ctx| {
        for (function, real, imaginary, value_real, value_imaginary) in REFERENCES {
            let argument = Region::exact(ctx, &decimal(real), &decimal(imaginary));
            let value = (*value_real, *value_imaginary);
            check(ctx, function, &[argument], PRECISION, value);
        }
        Ok(())
    })
}

#[test]
fn real_functions_contain_references() {
    with_ctx(|ctx| {
        // exp(1) and log(2) at 48 bits; the sweep above covers the rest.
        for index in [0, 5] {
            let (function, real, imaginary, value_real, value_imaginary) = REFERENCES[index];
            let argument = Region::exact(ctx, &decimal(real), &decimal(imaginary));
            check(
                ctx,
                function,
                &[argument],
                48,
                (value_real, value_imaginary),
            );
        }
        Ok(())
    })
}

#[test]
fn constants_contain_references() {
    with_ctx(|ctx| {
        let pi = "3.141592653589793238462643383279502884197169399375105820974944";
        check(ctx, "pi", &[], 48, (pi, "0"));
        check(ctx, "pi", &[], 61, (pi, "0"));
        let e = "2.718281828459045235360287471352662497757247093699959574966968";
        check(ctx, "E", &[], 48, (e, "0"));
        check(ctx, "E", &[], 61, (e, "0"));
        Ok(())
    })
}

#[test]
fn precision_follows_the_request() {
    with_ctx(|ctx| {
        let function = ctx.registry().function("pi").unwrap();
        let narrow = enclose(ctx, function, &[], 64)?;
        assert!(narrow.narrower_than(56));
        let wide = enclose(ctx, function, &[], 20)?;
        assert!(wide.narrower_than(14));
        assert!(wide.overlaps(&narrow));
        Ok(())
    })
}

#[test]
fn wide_arguments_widen_the_result() {
    with_ctx(|ctx| {
        // exp over [1 - 2^-10, 1 + 2^-10] contains exp(1) and is about
        // e·2^-10 wide.
        let center = verin_arithmetic::Dyadic::ONE;
        let radius = verin_arithmetic::Dyadic::power_of_two(-10);
        let argument = Region::real(verin_arithmetic::Ball::new(center, &radius).unwrap());
        let exp = ctx.registry().function("exp").unwrap();
        let value = enclose(ctx, exp, &[argument], 32)?;
        let expected = reference("2.718281828459045235360287471352662497757247093699959574966968");
        assert!(value.overlaps(&Region::real(expected)));
        assert!(value.narrower_than(6));
        assert!(!value.narrower_than(9));
        Ok(())
    })
}

#[test]
fn poles_and_cuts_are_never_junk() {
    with_ctx(|ctx| {
        let zero = rational(ctx, 0, 1);
        // log of an exact zero is undefined.
        let origin = Region::exact(ctx, &zero, &zero);
        assert!(matches!(
            enclose_named(ctx, "log", &[origin]),
            Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            })
        ));
        // A box crossing the negative real axis cannot be decided.
        let radius = verin_arithmetic::Dyadic::power_of_two(-8);
        let crossing = Region {
            real: verin_arithmetic::Ball::from_integer(&Integer::from_i64(-1), 64).unwrap(),
            imaginary: verin_arithmetic::Ball::new(verin_arithmetic::Dyadic::ZERO, &radius)
                .unwrap(),
        };
        assert!(matches!(
            enclose_named(ctx, "log", &[crossing]),
            Err(Error {
                kind: ErrorKind::PrecisionNotReached,
                ..
            })
        ));
        // tan near π/2: a box around 1.5707963 contains the pole.
        let near_pole = verin_arithmetic::Ball::new(
            verin_arithmetic::Dyadic::from_parts(Integer::from_i64(201), -7).unwrap(),
            &verin_arithmetic::Dyadic::power_of_two(-4),
        )
        .unwrap();
        let tan = ctx.registry().function("tan").unwrap();
        assert!(matches!(
            enclose(ctx, tan, &[Region::real(near_pole)], 16),
            Err(Error {
                kind: ErrorKind::PrecisionNotReached,
                ..
            })
        ));
        Ok(())
    })
}

#[test]
fn malformed_calls_are_usage_errors() {
    with_ctx(|ctx| {
        let function = ctx.registry().function("exp").unwrap();
        let key = ctx.registry().property_key("enclosure").unwrap();
        let Some(PropertyValue::Native(hook)) = ctx.property(function, key) else {
            panic!("exp has an enclosure")
        };
        for arguments in [
            vec![],
            vec![Value::Integer(Integer::from_i64(0))],
            vec![Value::Integer(Integer::from_i64(64)), Value::Nothing],
        ] {
            assert!(matches!(
                hook(ctx, &arguments),
                Err(Error {
                    kind: ErrorKind::InvalidArgument { .. },
                    ..
                })
            ));
        }
        Ok(())
    })
}

fn rejects_unrepresentable_top(name: &str) {
    with_ctx(|ctx| {
        let huge = verin_arithmetic::Dyadic::power_of_two(i64::MAX);
        let argument = Region::real(verin_arithmetic::Ball::from_dyadic(huge));
        assert!(matches!(
            enclose_named(ctx, name, &[argument]),
            Err(Error {
                kind: ErrorKind::PrecisionNotReached,
                ..
            })
        ));
        Ok(())
    })
}

#[test]
fn exponential_rejects_unrepresentable_top() {
    rejects_unrepresentable_top("exp");
}

#[test]
fn logarithm_rejects_unrepresentable_top() {
    rejects_unrepresentable_top("log");
}

#[test]
fn sine_rejects_unrepresentable_top() {
    rejects_unrepresentable_top("sin");
}

#[test]
fn cosine_rejects_unrepresentable_top() {
    rejects_unrepresentable_top("cos");
}

#[test]
fn arctangent_rejects_unrepresentable_top() {
    rejects_unrepresentable_top("arctan");
}
