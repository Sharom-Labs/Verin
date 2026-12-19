//! Seeded sweeps for the inverse and hyperbolic enclosures, independent of
//! their code: each inverse composed with its forward function (`sin`,
//! `cos`, `tan` from the older enclosures; `sinh`, `cosh`, `tanh`, which are
//! checked against `exp` here) gives the argument back, the value lies in
//! the principal range, a box holds the values at its corners, and a point
//! on a cut agrees with the limit from its stated side only.

use verin_arithmetic::{Ball, Dyadic, Integer};

use super::boxes::*;
use crate::*;

const PRECISION_BITS: u64 = 96;

/// SplitMix64, seeded, so every run checks the same points.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A dyadic in `(-2^size, 2^size)` with a 30-bit mantissa.
    fn dyadic(&mut self, size: i64) -> Dyadic {
        let mantissa = (self.next() >> 34) as i64;
        let mantissa = if self.next().is_multiple_of(2) {
            mantissa
        } else {
            -mantissa
        };
        Dyadic::from_parts(Integer::from_i64(mantissa), size - 30).unwrap()
    }

    /// A point: both parts of mixed sizes, sometimes on an axis.
    fn point(&mut self) -> Region {
        let sizes = [-12, -3, 0, 1, 2, 4];
        let real_size = sizes[(self.next() % 6) as usize];
        let real = self.dyadic(real_size);
        let imaginary_size = sizes[(self.next() % 6) as usize];
        let imaginary = self.dyadic(imaginary_size);
        let (real, imaginary) = match self.next() % 5 {
            0 => (Dyadic::ZERO, imaginary),
            1 => (real, Dyadic::ZERO),
            _ => (real, imaginary),
        };
        Region {
            real: Ball::from_dyadic(real),
            imaginary: Ball::from_dyadic(imaginary),
        }
    }
}

fn product(a: &Region, b: &Region, run: &verin_execution::Run) -> Region {
    let w = PRECISION_BITS + 32;
    let times = |x: &Ball, y: &Ball| x.multiply(y, w, run).unwrap();
    Region {
        real: times(&a.real, &b.real)
            .subtract(&times(&a.imaginary, &b.imaginary), w)
            .unwrap(),
        imaginary: times(&a.real, &b.imaginary)
            .add(&times(&a.imaginary, &b.real), w)
            .unwrap(),
    }
}

/// `(exp z ∓ exp(-z)) / 2`.
fn from_exponentials(ctx: &Ctx<'_>, z: &Region, minus: bool) -> Option<Region> {
    let w = PRECISION_BITS + 32;
    let up = single(ctx, "exp", z, PRECISION_BITS).ok()?;
    let negated = Region {
        real: z.real.negate(),
        imaginary: z.imaginary.negate(),
    };
    let down = single(ctx, "exp", &negated, PRECISION_BITS).ok()?;
    let combine = |a: &Ball, b: &Ball| {
        let sum = if minus { a.subtract(b, w) } else { a.add(b, w) }.unwrap();
        Ball::new(
            sum.midpoint().multiply_by_power_of_two(-1).unwrap(),
            &sum.radius().multiply_by_power_of_two(-1).unwrap(),
        )
        .unwrap()
    };
    Some(Region {
        real: combine(&up.real, &down.real),
        imaginary: combine(&up.imaginary, &down.imaginary),
    })
}

/// Every point of the ball is at most `limit` (with a little slack).
fn at_most(ball: &Ball, limit: f64) -> bool {
    let bound = Ball::from_rational(
        &decimal(&format!("{limit:.12}")),
        64,
        &verin_execution::Run::unlimited(),
    )
    .unwrap();
    !matches!(ball.compare(&bound), Some(std::cmp::Ordering::Greater))
}

fn at_least(ball: &Ball, limit: f64) -> bool {
    at_most(&ball.negate(), -limit)
}

const HALF_PI: f64 = std::f64::consts::FRAC_PI_2 + 1e-9;
const PI: f64 = std::f64::consts::PI + 1e-9;

/// The principal range of each inverse.
fn in_range(function: &str, value: &Region) -> bool {
    let (real, imaginary) = (&value.real, &value.imaginary);
    match function {
        "arcsin" | "arctan" => at_most(real, HALF_PI) && at_least(real, -HALF_PI),
        "arccos" => at_most(real, PI) && at_least(real, -1e-12),
        "arsinh" | "artanh" => at_most(imaginary, HALF_PI) && at_least(imaginary, -HALF_PI),
        "arcosh" => at_least(real, -1e-12) && at_most(imaginary, PI) && at_least(imaginary, -PI),
        _ => unreachable!(),
    }
}

const INVERSES: [(&str, &str); 6] = [
    ("arcsin", "sin"),
    ("arccos", "cos"),
    ("arctan", "tan"),
    ("arsinh", "sinh"),
    ("arcosh", "cosh"),
    ("artanh", "tanh"),
];

#[test]
#[ignore = "slow: hundreds of complex enclosures"]
fn inverses_give_the_argument_back_in_the_principal_range() {
    with_ctx(|ctx| {
        let mut random = Random(7);
        let mut checked = 0;
        for _ in 0..120 {
            let z = random.point();
            for (inverse, forward) in INVERSES {
                let Ok(value) = single(ctx, inverse, &z, PRECISION_BITS) else {
                    continue;
                };
                assert!(in_range(inverse, &value), "{inverse}({z:?}) = {value:?}");
                let Ok(back) = single(ctx, forward, &value, PRECISION_BITS) else {
                    continue;
                };
                assert!(back.overlaps(&z), "{forward}({inverse}({z:?})) = {back:?}");
                checked += 1;
            }
        }
        assert!(checked > 600, "{checked}");
        Ok(())
    })
}

#[test]
#[ignore = "slow: hundreds of complex enclosures"]
fn hyperbolic_functions_agree_with_exponentials() {
    with_ctx(|ctx| {
        let mut random = Random(11);
        for _ in 0..150 {
            let z = random.point();
            let sinh = single(ctx, "sinh", &z, PRECISION_BITS)?;
            let cosh = single(ctx, "cosh", &z, PRECISION_BITS)?;
            assert!(
                sinh.overlaps(&from_exponentials(ctx, &z, true).unwrap()),
                "sinh {z:?}"
            );
            assert!(
                cosh.overlaps(&from_exponentials(ctx, &z, false).unwrap()),
                "cosh {z:?}"
            );
            if let Ok(tanh) = single(ctx, "tanh", &z, PRECISION_BITS) {
                let back = product(&tanh, &cosh, ctx.run());
                assert!(back.overlaps(&sinh), "tanh {z:?}");
            }
        }
        Ok(())
    })
}

#[test]
#[ignore = "slow: hundreds of complex enclosures"]
fn boxes_hold_their_corners() {
    with_ctx(|ctx| {
        let mut random = Random(13);
        let functions = [
            "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh", "arsinh", "arcosh", "artanh",
        ];
        for round in 0..80 {
            let z = random.point();
            let radius = Dyadic::power_of_two(-4 - (random.next() % 30) as i64);
            let spread = Ball::new(Dyadic::ZERO, &radius).unwrap();
            let real_only = round % 3 == 0;
            let wide = Region {
                real: z.real.add(&spread, 200).unwrap(),
                imaginary: if real_only {
                    z.imaginary.clone()
                } else {
                    z.imaginary.add(&spread, 200).unwrap()
                },
            };
            for function in functions {
                let Ok(value) = single(ctx, function, &wide, 64) else {
                    continue;
                };
                for corner in corners(&wide) {
                    if let Ok(at) = single(ctx, function, &corner, 128) {
                        assert!(value.overlaps(&at), "{function} {wide:?} misses {corner:?}");
                    }
                }
            }
        }
        Ok(())
    })
}

/// The box widened by `2^-250` on every side.
fn loosen(region: &Region) -> Region {
    let slack = Ball::new(Dyadic::ZERO, &Dyadic::power_of_two(-250)).unwrap();
    Region {
        real: region.real.add(&slack, 400).unwrap(),
        imaginary: region.imaginary.add(&slack, 400).unwrap(),
    }
}

fn corners(region: &Region) -> Vec<Region> {
    let ends = |ball: &Ball| {
        if ball.is_exact() {
            vec![ball.midpoint().clone()]
        } else {
            vec![
                ball.midpoint().subtract(ball.radius()).unwrap(),
                ball.midpoint().add(ball.radius()).unwrap(),
            ]
        }
    };
    let mut points = Vec::new();
    for real in ends(&region.real) {
        for imaginary in ends(&region.imaginary) {
            points.push(Region {
                real: Ball::from_dyadic(real.clone()),
                imaginary: Ball::from_dyadic(imaginary),
            });
        }
    }
    points
}

#[test]
#[ignore = "slow: hundreds of complex enclosures"]
fn cut_points_take_the_limit_from_their_side() {
    check_cut_limits(64, 12);
}

#[test]
#[ignore = "slow: high-precision limits on both sides of the inverse-function cuts"]
fn high_precision_cut_points_take_the_limit_from_their_side() {
    check_cut_limits(2_176, 1);
}

fn check_cut_limits(bits: u64, rounds: usize) {
    with_ctx(|ctx| {
        let mut random = Random(17);
        // (function, on the imaginary axis?, sign of the cut's points, side
        // of the approach: the sign of the offset).
        let cuts = [
            ("arcsin", false, 1, -1),
            ("arcsin", false, -1, 1),
            ("arccos", false, 1, -1),
            ("arccos", false, -1, 1),
            ("artanh", false, 1, -1),
            ("artanh", false, -1, 1),
            ("arcosh", false, -1, 1),
            ("arctan", true, 1, 1),
            ("arctan", true, -1, -1),
            ("arsinh", true, 1, 1),
            ("arsinh", true, -1, -1),
        ];
        for _ in 0..rounds {
            // A size in (1, 9), beyond each branch point.
            let size = random.dyadic(3).abs().add(&Dyadic::ONE).unwrap();
            for (function, imaginary_axis, sign, side) in cuts {
                let along = if sign < 0 {
                    size.negate()
                } else {
                    size.clone()
                };
                let offset = Dyadic::power_of_two(-300);
                let off = |direction: i64| {
                    let across = if direction < 0 {
                        offset.negate()
                    } else {
                        offset.clone()
                    };
                    let (real, imaginary) = if imaginary_axis {
                        (across, along.clone())
                    } else {
                        (along.clone(), across)
                    };
                    Region {
                        real: Ball::from_dyadic(real),
                        imaginary: Ball::from_dyadic(imaginary),
                    }
                };
                let on = off(0);
                let on = if imaginary_axis {
                    Region {
                        real: Ball::from_dyadic(Dyadic::ZERO),
                        imaginary: on.imaginary,
                    }
                } else {
                    Region {
                        real: on.real,
                        imaginary: Ball::from_dyadic(Dyadic::ZERO),
                    }
                };
                let value = single(ctx, function, &on, bits)?;
                // The limits differ from these by about 2^-300.
                let near = loosen(&named(ctx, function, &[off(side)], bits + 64)?);
                let far = loosen(&named(ctx, function, &[off(-side)], bits + 64)?);
                assert!(
                    value.overlaps(&near),
                    "{function}({on:?}) is not the limit from its side: {value:?} {near:?} {far:?}"
                );
                assert!(
                    !value.overlaps(&far),
                    "{function}({on:?}) agrees with the other side"
                );
            }
        }
        Ok(())
    })
}
