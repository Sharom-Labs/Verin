//! Helpers for the enclosures of the inverse and hyperbolic functions:
//! stored reference rows, boxes, and the expected refusals.

use verin_arithmetic::{Ball, Dyadic, Integer};

use crate::*;

/// (function, real argument, imaginary argument, real value, imaginary
/// value), from mpmath 1.3 at 70 digits, rounded to 60 decimals.
pub type Row = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    &'static str,
);

/// The exact point `real + imaginary i` (decimals of dyadics stay exact).
pub fn point(ctx: &Ctx<'_>, real: &str, imaginary: &str) -> Region {
    Region::exact(ctx, &decimal(real), &decimal(imaginary))
}

/// `midpoint ± 2^exponent` on the real axis.
pub fn interval(ctx: &Ctx<'_>, midpoint: &str, exponent: i64) -> Ball {
    let center = Ball::from_rational(&decimal(midpoint), PRECISION + 32, ctx.run()).unwrap();
    let spread = Ball::new(Dyadic::ZERO, &Dyadic::power_of_two(exponent)).unwrap();
    center.add(&spread, PRECISION + 32).unwrap()
}

/// The real number `value` with an imaginary part from `low` to `high`
/// (`low` and `high` among `-1, 0, 1`, times `2^-20`).
pub fn vertical(ctx: &Ctx<'_>, value: &str, low: i64, high: i64) -> Region {
    let scale = Dyadic::power_of_two(-21);
    let midpoint = Dyadic::from_integer(&Integer::from_i64(low + high));
    let radius = Dyadic::from_integer(&Integer::from_i64(high - low));
    Region {
        real: point(ctx, value, "0").real,
        imaginary: Ball::new(
            midpoint.multiply(&scale, ctx.run()).unwrap(),
            &radius.multiply(&scale, ctx.run()).unwrap(),
        )
        .unwrap(),
    }
}

/// `value i` with a real part from `low` to `high` (as in [`vertical`]).
pub fn horizontal(ctx: &Ctx<'_>, value: &str, low: i64, high: i64) -> Region {
    let column = vertical(ctx, value, low, high);
    Region {
        real: column.imaginary,
        imaginary: column.real,
    }
}

pub fn named(
    ctx: &Ctx<'_>,
    function: &str,
    arguments: &[Region],
    precision: u64,
) -> Result<Region, Error> {
    enclose(
        ctx,
        ctx.registry().function(function).unwrap(),
        arguments,
        precision,
    )
}

/// [`named`] with one argument.
pub fn single(
    ctx: &Ctx<'_>,
    function: &str,
    argument: &Region,
    precision: u64,
) -> Result<Region, Error> {
    named(ctx, function, std::slice::from_ref(argument), precision)
}

/// Narrower than `2^-(precision - 8)` relative to the ball's size (at
/// least one).
fn narrow(ball: &Ball, precision: u64) -> bool {
    let mantissa = ball.midpoint().mantissa();
    let size = if mantissa.is_zero() {
        0
    } else {
        (ball.midpoint().exponent() + mantissa.bit_length() as i64).max(0)
    };
    *ball.radius() < Dyadic::power_of_two(size - precision as i64 + 7)
}

/// The enclosure at `precision` meets the reference, is narrow, and has an
/// exactly zero part wherever the reference part is zero.
pub fn check(ctx: &Ctx<'_>, row: &Row, precision: u64) {
    let (function, real, imaginary, value_real, value_imaginary) = *row;
    let value = named(ctx, function, &[point(ctx, real, imaginary)], precision)
        .unwrap_or_else(|error| panic!("{function}({real} + {imaginary} i): {error:?}"));
    let expected = Region {
        real: reference(value_real),
        imaginary: reference(value_imaginary),
    };
    assert!(
        value.overlaps(&expected),
        "{function}({real} + {imaginary} i) misses its reference: {value:?}"
    );
    assert!(
        narrow(&value.real, precision) && narrow(&value.imaginary, precision),
        "{function}({real} + {imaginary} i) is too wide: {value:?}"
    );
    for (part, text) in [
        (&value.real, value_real),
        (&value.imaginary, value_imaginary),
    ] {
        if text == "0" {
            let zero = part.is_exact() && part.midpoint().is_zero();
            assert!(
                zero,
                "{function}({real} + {imaginary} i) is not exactly zero: {value:?}"
            );
        }
    }
}

/// [`check`] for the rows at `indices`.
pub fn check_some(ctx: &Ctx<'_>, rows: &[Row], indices: &[usize], precision: u64) {
    for &index in indices {
        check(ctx, &rows[index], precision);
    }
}

pub fn is_not_determined(result: &Result<Region, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::PrecisionNotReached,
            ..
        })
    )
}

pub fn is_undefined_box(result: &Result<Region, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        })
    )
}

/// Whether the ball holds the reference value.
pub fn holds(ball: &Ball, value: &str) -> bool {
    let reference = reference(value);
    !matches!(
        ball.compare(&reference),
        Some(std::cmp::Ordering::Less | std::cmp::Ordering::Greater)
    )
}

/// The ends `exp(±2^60)` have too many digits for an exact sum, which once
/// asked for 2^57 bytes.
#[test]
fn an_exponential_over_a_very_wide_interval_is_enclosed() {
    with_ctx(|ctx| {
        for precision in [64, 4_096] {
            for radius in [20, 58] {
                let ball = Region::real(interval(ctx, "0", radius));
                let value = single(ctx, "exp", &ball, precision)?;
                assert!(holds(&value.real, "0") && holds(&value.real, "1000"));
            }
        }
        Ok(())
    });
}
