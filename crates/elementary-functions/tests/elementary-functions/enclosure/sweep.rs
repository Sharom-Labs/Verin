//! Seeded sweeps: every enclosure must contain the independent reference
//! (the previous ball-arithmetic code, see [`super::reference`]) evaluated
//! 64 bits more precisely at the argument's centre and corners, and the
//! same sweep must catch a deliberately too narrow radius.

use verin_arithmetic::{Ball, Dyadic, Integer};
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
use verin_execution::Run;

use super::reference;
use crate::*;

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

    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + (self.next() % (high - low + 1) as u64) as i64
    }

    /// A dyadic with a 62-bit mantissa and `2^(size-1) <= |d| < 2^size`.
    fn dyadic(&mut self, size: i64, positive: bool) -> Dyadic {
        let mantissa = (self.next() >> 2) | (1 << 61);
        let negative = !positive && self.next().is_multiple_of(2);
        let mantissa = Integer::from_i64(if negative {
            -(mantissa as i64)
        } else {
            mantissa as i64
        });
        Dyadic::from_parts(mantissa, size - 62).unwrap()
    }

    /// A radius: zero, about the precision, or wide (up to one).
    fn radius(&mut self, precision: u64) -> Dyadic {
        match self.next() % 3 {
            0 => Dyadic::ZERO,
            1 => Dyadic::power_of_two(-(precision as i64) - self.between(0, 10)),
            _ => Dyadic::power_of_two(-self.between(0, 12)),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Function {
    Exp,
    Log,
    Sin,
    Cos,
    Tan,
}

impl Function {
    fn name(self) -> &'static str {
        match self {
            Function::Exp => "exp",
            Function::Log => "log",
            Function::Sin => "sin",
            Function::Cos => "cos",
            Function::Tan => "tan",
        }
    }
}

/// The reference enclosure at `precision` bits. Only the exponential
/// case is also used with a non-point argument.
/// The sine and the cosine of `a + b·i`.
fn sine_and_cosine(point: &Region, precision: u64) -> Option<(Region, Region)> {
    let run = Run::unlimited();
    let (a, b) = (&point.real, &point.imaginary);
    let product = |x: &Ball, y: &Ball| x.multiply(y, precision, &run).ok();
    let (sine, cosine) = reference::sine_cosine(a, precision, &run).ok()?;
    let up = reference::exponential(b, precision, &run).ok()?;
    let down = reference::exponential(&b.negate(), precision, &run).ok()?;
    let cosh = reference::scale(&up.add(&down, precision).ok()?, -1).ok()?;
    let sinh = reference::scale(&up.subtract(&down, precision).ok()?, -1).ok()?;
    let of_sine = Region {
        real: product(&sine, &cosh)?,
        imaginary: product(&cosine, &sinh)?,
    };
    let of_cosine = Region {
        real: product(&cosine, &cosh)?,
        imaginary: product(&sine, &sinh)?.negate(),
    };
    Some((of_sine, of_cosine))
}

fn expected(function: Function, point: &Region, precision: u64) -> Option<Region> {
    let run = Run::unlimited();
    let (a, b) = (&point.real, &point.imaginary);
    let real = b.is_exact() && b.midpoint().is_zero();
    let product = |x: &Ball, y: &Ball| x.multiply(y, precision, &run).ok();
    let value = match function {
        Function::Exp => {
            let magnitude = reference::exponential(a, precision, &run).ok()?;
            let (sine, cosine) = reference::sine_cosine(b, precision, &run).ok()?;
            Region {
                real: product(&magnitude, &cosine)?,
                imaginary: product(&magnitude, &sine)?,
            }
        }
        Function::Sin => sine_and_cosine(point, precision)?.0,
        Function::Cos => sine_and_cosine(point, precision)?.1,
        Function::Tan if real => {
            let (sine, cosine) = reference::sine_cosine(a, precision, &run).ok()?;
            Region::real(sine.divide(&cosine, precision, &run).ok()?)
        }
        Function::Tan => return None,
        Function::Log => {
            let norm = product(a, a)?.add(&product(b, b)?, precision).ok()?;
            let modulus = reference::scale(&reference::logarithm(&norm, precision, &run).ok()?, -1);
            Region {
                real: modulus.ok()?,
                imaginary: argument(a, b, precision)?,
            }
        }
    };
    Some(value)
}

/// `arg(a + bi)` off the negative real axis, from the reference `atan`.
fn argument(a: &Ball, b: &Ball, precision: u64) -> Option<Ball> {
    let run = Run::unlimited();
    let zero = Ball::from_dyadic(Dyadic::ZERO);
    let atan = |t: Ball| reference::inverse_tangent(&t, precision, &run).ok();
    let half_pi = reference::scale(&reference::pi(precision, &run).ok()?, -1).ok()?;
    match (a.compare(&zero), b.compare(&zero)) {
        (Some(std::cmp::Ordering::Greater), _) => atan(b.divide(a, precision, &run).ok()?),
        (_, Some(std::cmp::Ordering::Greater)) => half_pi
            .subtract(&atan(a.divide(b, precision, &run).ok()?)?, precision)
            .ok(),
        (_, Some(std::cmp::Ordering::Less)) => half_pi
            .negate()
            .subtract(&atan(a.divide(b, precision, &run).ok()?)?, precision)
            .ok(),
        _ => None,
    }
}

/// Whether every point of `inner` lies in `outer`.
fn contains(outer: &Region, inner: &Region) -> bool {
    let within = |outer: &Ball, inner: &Ball| {
        let (outer_lower, outer_upper) = outer.enclosure();
        let (inner_lower, inner_upper) = inner.enclosure();
        outer_lower <= inner_lower && inner_upper <= outer_upper
    };
    within(&outer.real, &inner.real) && within(&outer.imaginary, &inner.imaginary)
}

/// Whether the boxes share no point.
fn disjoint(left: &Region, right: &Region) -> bool {
    let apart = |left: &Ball, right: &Ball| {
        let (left_lower, left_upper) = left.enclosure();
        let (right_lower, right_upper) = right.enclosure();
        left_upper < right_lower || right_upper < left_lower
    };
    apart(&left.real, &right.real) || apart(&left.imaginary, &right.imaginary)
}

/// Where the function's value at an exact point lies relative to `value`.
enum Verdict {
    /// Inside: a reference box lies wholly inside `value`.
    Inside,
    /// Outside: a reference box is disjoint from `value`, so the value
    /// misses it for certain.
    Outside(Region),
    /// Even a reference 448 bits more precise straddles an edge.
    Undecided(Region),
}

/// Refines the reference until it decides, or `None` where the reference
/// itself has no value (a pole, a cut).
fn judge(value: &Region, function: Function, point: &Region, precision: u64) -> Option<Verdict> {
    let mut last = None;
    for extra in [64, 192, 320, 448] {
        let reference = expected(function, point, precision + extra)?;
        if contains(value, &reference) {
            return Some(Verdict::Inside);
        }
        if disjoint(value, &reference) {
            return Some(Verdict::Outside(reference));
        }
        last = Some(reference);
    }
    last.map(Verdict::Undecided)
}

/// The centre and the corners of a box, as exact points.
fn samples(region: &Region) -> Vec<Region> {
    let ends = |ball: &Ball| {
        let mut ends = vec![ball.midpoint().clone()];
        if !ball.is_exact() {
            ends.push(ball.midpoint().subtract(ball.radius()).unwrap());
            ends.push(ball.midpoint().add(ball.radius()).unwrap());
        }
        ends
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

/// A random argument box for `function`: real or complex, at a size where
/// the function is interesting (log: positive reals, and near 1).
fn argument_box(random: &mut Random, function: Function, precision: u64) -> Region {
    let complex = !matches!(function, Function::Tan) && random.next().is_multiple_of(3);
    let size = |random: &mut Random| match function {
        Function::Exp => random.between(-30, 6),
        Function::Log => random.between(-30, 30),
        _ => random.between(-30, 8),
    };
    let ball = |random: &mut Random, midpoint: Dyadic| {
        Ball::new(midpoint, &random.radius(precision)).unwrap()
    };
    if complex {
        let real = {
            let size = random.between(-10, 4);
            random.dyadic(size, false)
        };
        let imaginary = {
            let size = random.between(-10, 4);
            random.dyadic(size, false)
        };
        return Region {
            real: ball(random, real),
            imaginary: ball(random, imaginary),
        };
    }
    let midpoint = if matches!(function, Function::Log) && random.next().is_multiple_of(4) {
        // 1 ± a little.
        let offset = {
            let size = random.between(-60, -1);
            random.dyadic(size, false)
        };
        Dyadic::ONE.add(&offset).unwrap()
    } else {
        let positive = matches!(function, Function::Log);
        let size = size(random);
        random.dyadic(size, positive)
    };
    Region::real(ball(random, midpoint))
}

/// The points checked, the certain misses of `transform(enclosure)` (the
/// value at some sample lies outside), and the undecided ones.
struct Outcome {
    checked: usize,
    outside: Vec<String>,
    undecided: Vec<String>,
}

fn sweep(seed: u64, points: usize, transform: impl Fn(Region) -> Region) -> Outcome {
    let mut random = Random(seed);
    let mut outcome = Outcome {
        checked: 0,
        outside: Vec::new(),
        undecided: Vec::new(),
    };
    with_ctx(|ctx| {
        let functions = [
            Function::Exp,
            Function::Log,
            Function::Sin,
            Function::Cos,
            Function::Tan,
        ];
        for precision in [16u64, 53, 64, 128, 200] {
            for function in functions {
                let id = ctx.registry().function(function.name()).unwrap();
                for _ in 0..points {
                    let argument = argument_box(&mut random, function, precision);
                    let Ok(value) = enclose(ctx, id, std::slice::from_ref(&argument), precision)
                    else {
                        continue;
                    };
                    let value = transform(value);
                    let mut any = false;
                    for sample in samples(&argument) {
                        let Some(verdict) = judge(&value, function, &sample, precision) else {
                            continue;
                        };
                        any = true;
                        let describe = |reference: &Region| {
                            format!(
                                "{} at {precision} bits: {argument:?} gave {value:?}, \
                                 reference at {sample:?} is {reference:?}",
                                function.name()
                            )
                        };
                        match verdict {
                            Verdict::Inside => continue,
                            Verdict::Outside(reference) => {
                                outcome.outside.push(describe(&reference))
                            }
                            Verdict::Undecided(reference) => {
                                outcome.undecided.push(describe(&reference))
                            }
                        }
                        break;
                    }
                    if any {
                        outcome.checked += 1;
                    }
                }
            }
        }
        Ok(())
    });
    outcome
}

#[test]
#[ignore = "slow: hundreds of reference enclosures in plain ball arithmetic"]
fn enclosures_contain_the_reference_at_random_points() {
    let outcome = sweep(0x5eed_0001, 24, |value| value);
    assert!(
        outcome.checked > 400,
        "only {} points checked",
        outcome.checked
    );
    let misses = [outcome.outside, outcome.undecided].concat();
    assert!(
        misses.is_empty(),
        "{} misses, first: {}",
        misses.len(),
        misses[0]
    );
}

#[test]
#[ignore = "slow: hundreds of reference enclosures in plain ball arithmetic"]
fn a_too_narrow_radius_is_caught() {
    // The same sweep with every radius shrunk by 2^20: most enclosures must
    // now miss the value for certain (a reference box disjoint from them).
    let shrink = |region: Region| {
        let narrow = |ball: Ball| {
            let radius = ball.radius().multiply_by_power_of_two(-20).unwrap();
            Ball::new(ball.midpoint().clone(), &radius).unwrap()
        };
        Region {
            real: narrow(region.real),
            imaginary: narrow(region.imaginary),
        }
    };
    let outcome = sweep(0x5eed_0002, 8, shrink);
    assert!(
        outcome.outside.len() * 4 > outcome.checked * 3,
        "only {} of {} too narrow enclosures were caught",
        outcome.outside.len(),
        outcome.checked
    );
}

#[test]
#[ignore = "slow: independent high-precision ball arithmetic at multiple endpoints"]
fn high_precision_exp_encloses_real_endpoints() {
    with_ctx(|ctx| {
        let f = ctx.registry().function("exp").unwrap();
        let short = Dyadic::from_parts(Integer::from_i64(-5), -2)?;
        let long = Dyadic::from_parts(Integer::ONE.shift_left(129).add(&Integer::ONE), -128)?;
        for (bits, midpoint, radius) in [
            (2304, short.clone(), Dyadic::ZERO),
            (8300, long.clone(), Dyadic::power_of_two(-8284)),
            (8300, long.negate(), Dyadic::ZERO),
            (
                8300,
                long.multiply_by_power_of_two(-2)?.negate(),
                Dyadic::ZERO,
            ),
            (2304, short, Dyadic::ONE),
        ] {
            let argument = Ball::new(midpoint, &radius)?;
            let actual = enclose(ctx, f, &[Region::real(argument.clone())], bits)?;
            for endpoint in [
                argument.midpoint().subtract(&radius)?,
                argument.midpoint().add(&radius)?,
            ] {
                let endpoint = Region::real(Ball::from_dyadic(endpoint));
                let reference = expected(Function::Exp, &endpoint, bits + 96).unwrap();
                assert!(contains(&actual, &reference));
            }
            if radius < Dyadic::ONE {
                assert!(actual.narrower_than(bits as i64 - 22));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent full-width sine and cosine enclosures"]
fn wide_circular_values_enclose_independent_series() {
    with_ctx(|ctx| {
        let base = Integer::ONE.shift_left(256).add(&Integer::from_u64(43));
        let wide = 20_448u64;
        let near_one_eighth = Integer::ONE.shift_left(wide - 3).add(
            &Integer::ONE
                .shift_left(wide * 5 / 6)
                .subtract(&Integer::ONE),
        );
        for (mantissa, exponent, bits) in [
            (base.clone(), -255, 8_300),
            (base.clone().negate(), -255, 8_300),
            (base, -258, 8_300),
            (near_one_eighth.negate(), -(wide as i64), wide),
        ] {
            let point = Region::real(Ball::from_dyadic(Dyadic::from_parts(mantissa, exponent)?));
            for function in [Function::Sin, Function::Cos] {
                let id = ctx.registry().function(function.name()).unwrap();
                let actual = enclose(ctx, id, std::slice::from_ref(&point), bits)?;
                let reference = expected(function, &point, bits + 96).unwrap();
                assert!(contains(&actual, &reference), "{}", function.name());
                assert!(actual.narrower_than(bits as i64 - 8));
            }
        }
        Ok(())
    });
}

fn short_real_series_enclose_reference(rows: &[(&str, Function)]) {
    with_ctx(|ctx| {
        let bits = 61;
        let point = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, 0, 1));
        for &(name, function) in rows {
            let f = ctx.registry().function(name).unwrap();
            let actual = enclose(ctx, f, std::slice::from_ref(&point), bits)?;
            let reference = expected(function, &point, bits + 48).unwrap();
            assert!(contains(&actual, &reference), "{name}");
            assert!(actual.narrower_than(bits as i64 - 8), "{name}");
        }
        Ok(())
    });
}

#[test]
fn a_short_real_exponential_series_encloses_an_independent_value() {
    short_real_series_enclose_reference(&[("exp", Function::Exp)]);
}

#[test]
fn a_short_real_sine_series_encloses_an_independent_value() {
    short_real_series_enclose_reference(&[("sin", Function::Sin)]);
}

#[test]
fn a_short_real_cosine_series_encloses_an_independent_value() {
    short_real_series_enclose_reference(&[("cos", Function::Cos)]);
}

#[test]
fn a_short_negative_exponential_has_a_full_relative_width_bound() {
    with_ctx(|ctx| {
        let bits = 61;
        let argument = rational(ctx, -109, 64);
        let point = Region::exact(ctx, &argument, &Rational::ZERO);
        let reference = expected(Function::Exp, &point, bits + 48).unwrap();
        let source = ctx.construct_builtin(BuiltinFunction::Exp, &[ctx.rational(argument)?])?;
        let ClosedEvaluation::Real(RealComponent::Enclosed(real)) =
            evaluate_closed(ctx, source, bits)?
        else {
            panic!("expected a real enclosure for exp(-109/64)");
        };
        let lower = real.midpoint().subtract(real.radius())?;
        let width = real.radius().multiply_by_power_of_two(1)?;
        assert!(width < lower.multiply_by_power_of_two(-(bits as i64))?);
        assert!(contains(&Region::real(real), &reference));
        Ok(())
    });
}

fn short_complex_value_contains_reference(function: Function) {
    with_ctx(|ctx| {
        let bits = 61;
        let point = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, -3, 8));
        let name = function.name();
        let f = ctx.registry().function(name).unwrap();
        let actual = enclose(ctx, f, std::slice::from_ref(&point), bits)?;
        let reference = expected(function, &point, bits + 40).unwrap();
        assert!(contains(&actual, &reference), "{name}");
        assert!(actual.narrower_than(bits as i64 - 8), "{name}");
        Ok(())
    });
}

#[test]
fn short_complex_exp_encloses_an_independent_value() {
    short_complex_value_contains_reference(Function::Exp);
}

#[test]
fn short_complex_sin_encloses_an_independent_value() {
    short_complex_value_contains_reference(Function::Sin);
}

#[test]
fn short_complex_cos_encloses_an_independent_value() {
    short_complex_value_contains_reference(Function::Cos);
}

fn short_complex_tangent_contains_reference(hyperbolic: bool) {
    with_ctx(|ctx| {
        let bits = 61;
        let work = bits + 40;
        let point = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, -3, 8));
        let rotated = if hyperbolic {
            Region {
                real: point.imaginary.negate(),
                imaginary: point.real.clone(),
            }
        } else {
            point.clone()
        };
        let (sin, cos) = sine_and_cosine(&rotated, work).unwrap();
        let tan = quotient_reference(&sin, &cos, work, ctx.run());
        let (name, reference) = if hyperbolic {
            (
                "tanh",
                Region {
                    real: tan.imaginary,
                    imaginary: tan.real.negate(),
                },
            )
        } else {
            ("tan", tan)
        };
        let actual = super::boxes::single(ctx, name, &point, bits)?;
        assert!(actual.narrower_than(bits as i64 - 8), "{name}");
        assert!(contains(&actual, &reference), "{name}");
        Ok(())
    });
}

#[test]
fn short_complex_tan_encloses_an_independent_value() {
    short_complex_tangent_contains_reference(false);
}

#[test]
fn short_tangent_encloses_its_negative_value_past_the_first_pole() {
    with_ctx(|ctx| {
        let bits = 61;
        let work = bits + 40;
        let point = Region::exact(ctx, &rational(ctx, 7, 4), &Rational::ZERO);
        let (sin, cos) = reference::sine_cosine(&point.real, work, ctx.run())?;
        let reference = Region::real(sin.divide(&cos, work, ctx.run())?);
        let actual = super::boxes::single(ctx, "tan", &point, bits)?;
        assert!(actual.narrower_than(bits as i64 - 8));
        assert!(contains(&actual, &reference));
        Ok(())
    });
}

#[test]
fn short_complex_tanh_encloses_an_independent_value() {
    short_complex_tangent_contains_reference(true);
}

#[test]
#[ignore = "slow: independent high-precision trigonometric and exponential series"]
fn high_precision_exp_encloses_a_complex_point() {
    with_ctx(|ctx| {
        let short = Region::exact(ctx, &rational(ctx, 5, 4), &rational(ctx, 3, 8));
        // Exercise exact nonzero chunks of both signs in the wide input.
        let dyadic = Dyadic::power_of_two(-3)
            .add(&Dyadic::power_of_two(-159))?
            .subtract(&Dyadic::power_of_two(-4_101))?
            .add(&Dyadic::power_of_two(-8_201))?;
        let wide = Region {
            real: Ball::from_dyadic(dyadic.negate()),
            imaginary: Ball::from_dyadic(dyadic),
        };
        let f = ctx.registry().function("exp").unwrap();
        for (argument, bits) in [(short, 2_304), (wide, 8_448)] {
            let actual = enclose(ctx, f, std::slice::from_ref(&argument), bits)?;
            let reference = expected(Function::Exp, &argument, bits + 96).unwrap();
            assert!(contains(&actual, &reference));
            assert!(actual.narrower_than(bits as i64 - 8));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision exponential series"]
fn exponential_encloses_full_width_arguments_at_uneven_precisions() {
    with_ctx(|ctx| {
        for (n, bits) in [(17, 3_413), (-17, 3_447), (19, 8_891)] {
            let grid = bits + 40;
            let (mantissa, _) = Integer::from_i64(n)
                .shift_left(grid)
                .divide_floor(&Integer::from_i64(12), ctx.run())?;
            let argument = Dyadic::from_parts(mantissa, -(grid as i64))?;
            let point = Region::real(Ball::from_dyadic(argument));
            let actual = super::boxes::single(ctx, "exp", &point, bits)?;
            let reference = reference::exponential(&point.real, bits + 96, ctx.run())?;
            assert!(contains(&actual, &Region::real(reference)));
            assert!(actual.narrower_than(bits as i64 - 8));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision logarithm from a linear atanh sum"]
fn wide_logarithm_contains_independent_bounds() {
    with_ctx(|ctx| {
        let bits = 8_448;
        let id = ctx.registry().function("log").unwrap();
        for (real, denominator, imaginary) in [(5, 4, 0), (5, 4, 3), (7, 8, 0), (1013, 1024, 0)] {
            let point = Region::exact(
                ctx,
                &rational(ctx, real, denominator),
                &rational(ctx, imaginary, 8),
            );
            let actual = enclose(ctx, id, std::slice::from_ref(&point), bits)?;
            let reference = expected(Function::Log, &point, bits + 128).unwrap();
            assert!(actual.narrower_than(bits as i64 - 8));
            assert!(contains(&actual, &reference));
        }
        Ok(())
    });
}

fn short_real_log_contains_reference(rows: &[(i64, i64)]) {
    with_ctx(|ctx| {
        let bits = 61;
        for &(n, d) in rows {
            let point = Region::exact(ctx, &rational(ctx, n, d), &Rational::ZERO);
            let reference = reference::logarithm(&point.real, bits + 56, ctx.run())?;
            let actual = super::boxes::single(ctx, "log", &point, bits)?;
            assert!(contains(&actual, &Region::real(reference)));
            assert!(actual.narrower_than(bits as i64 - 8));
        }
        Ok(())
    });
}

#[test]
fn short_real_log_of_a_small_value_contains_an_independent_value() {
    short_real_log_contains_reference(&[(5, 32)]);
}

#[test]
fn short_real_log_of_a_large_value_contains_an_independent_value() {
    short_real_log_contains_reference(&[(11, 2)]);
}

#[test]
fn short_exponential_encloses_both_ends_of_a_narrow_argument() {
    with_ctx(|ctx| {
        let bits = 61;
        for n in [-3, 3] {
            let midpoint = Dyadic::from_parts(Integer::from_i64(n), -3)?;
            let radius = Dyadic::power_of_two(-70);
            let endpoints = [midpoint.subtract(&radius)?, midpoint.add(&radius)?];
            let input = Ball::new(midpoint, &radius)?;
            let actual = super::boxes::single(ctx, "exp", &Region::real(input), bits)?;
            for endpoint in endpoints {
                let reference =
                    reference::exponential(&Ball::from_dyadic(endpoint), bits + 56, ctx.run())?;
                assert!(contains(&actual, &Region::real(reference)));
            }
            assert!(actual.narrower_than(bits as i64 - 8));
        }
        Ok(())
    });
}

fn short_real_inverse_contains_reference(name: &str, numerator: i64) {
    with_ctx(|ctx| {
        let bits = 61;
        let work = bits + 56;
        let run = ctx.run();
        let zero = rational(ctx, 0, 1);
        let point = Region::exact(ctx, &rational(ctx, numerator, 8), &zero);
        let x = &point.real;
        let atan = if name == "arctan" {
            reference::inverse_tangent(x, work, run)?
        } else {
            // In the short real branch, asin(x) = atan(x / sqrt(1-x²)).
            // This uses an independent reference angle rather than the
            // arcsine Taylor recurrence under test.
            let one = Ball::from_dyadic(Dyadic::ONE);
            let other = one
                .subtract(&x.multiply(x, work, run)?, work)?
                .square_root(work, run)?;
            reference::inverse_tangent(&x.divide(&other, work, run)?, work, run)?
        };
        let reference = if name == "arccos" {
            reference::scale(&reference::pi(work, run)?, -1)?.subtract(&atan, work)?
        } else {
            atan
        };
        let actual = super::boxes::single(ctx, name, &point, bits)?;
        assert!(actual.narrower_than(bits as i64 - 8));
        assert!(contains(&actual, &Region::real(reference)));
        Ok(())
    });
}

#[test]
fn short_arcsine_contains_an_independent_real_value() {
    short_real_inverse_contains_reference("arcsin", 3);
}

#[test]
fn short_arccosine_contains_an_independent_real_value() {
    short_real_inverse_contains_reference("arccos", -4);
}

#[test]
fn short_arctangent_contains_an_independent_real_value() {
    short_real_inverse_contains_reference("arctan", -15);
}

#[test]
fn short_angle_contains_an_independent_point_angle_below_the_cut() {
    with_ctx(|ctx| {
        let bits = 61;
        let zero = rational(ctx, 0, 1);
        let x = Region::exact(ctx, &rational(ctx, -3, 8), &zero);
        let y = Region::exact(ctx, &rational(ctx, -5, 4), &zero);
        let reference = argument(&x.real, &y.real, bits + 56).unwrap();
        let function = ctx.registry().function("arctan_xy").unwrap();
        let actual = enclose(ctx, function, &[x, y], bits)?;
        assert!(actual.narrower_than(bits as i64 - 8));
        assert!(contains(&actual, &Region::real(reference)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision inverse tangent and pi series"]
fn high_precision_angle_contains_independent_bounds() {
    with_ctx(|ctx| {
        let unary = ctx.registry().function("arctan").unwrap();
        let coordinate = ctx.registry().function("arctan_xy").unwrap();
        let point = |n, d| Region::exact(ctx, &rational(ctx, n, d), &Rational::ZERO);
        for bits in [2_176, 8_256, 16_448] {
            for (n, d) in [(-5, 4), (7, 16), (-7, 16), (1, 1)] {
                let point = point(n, d);
                let actual = enclose(ctx, unary, std::slice::from_ref(&point), bits)?;
                let reference = reference::inverse_tangent(&point.real, bits + 96, ctx.run())?;
                assert!(actual.narrower_than(bits as i64 - 8));
                assert!(contains(&actual, &Region::real(reference)));
            }
            for (x, y) in [(point(-5, 4), point(3, 8)), (point(3, 8), point(-5, 4))] {
                let reference = argument(&x.real, &y.real, bits + 96).unwrap();
                let actual = enclose(ctx, coordinate, &[x, y], bits)?;
                assert!(actual.narrower_than(bits as i64 - 8));
                assert!(contains(&actual, &Region::real(reference)));
            }
        }
        let bits = 20_448;
        let grid = bits + 32;
        let (mantissa, _) = Integer::from_u64(4)
            .shift_left(grid)
            .divide_floor(&Integer::from_u64(11), ctx.run())?;
        let dense = Region::real(Ball::from_dyadic(Dyadic::from_parts(
            mantissa,
            -(grid as i64),
        )?));
        let actual = enclose(ctx, unary, std::slice::from_ref(&dense), bits)?;
        let reference = reference::inverse_tangent(&dense.real, bits + 96, ctx.run())?;
        assert!(actual.narrower_than(bits as i64 - 8));
        assert!(contains(&actual, &Region::real(reference)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision sine, cosine and exponential series"]
fn high_precision_circular_functions_contain_complex_references() {
    with_ctx(|ctx| {
        let bits = 2_200;
        let work = bits + 112;
        let point = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, 3, 8));
        for function in [Function::Sin, Function::Cos] {
            let id = ctx.registry().function(function.name()).unwrap();
            let actual = enclose(ctx, id, std::slice::from_ref(&point), bits)?;
            assert!(contains(
                &actual,
                &expected(function, &point, work).unwrap()
            ));
            assert!(actual.narrower_than(bits as i64 - 8));
        }
        // tan(a+ib)=(sin(2a)+i sinh(2b))/(cos(2a)+cosh(2b)),
        // instead of the implementation's quotient of complex sin and cos.
        let run = ctx.run();
        let a = reference::scale(&point.real, 1)?;
        let b = reference::scale(&point.imaginary, 1)?;
        let (s, c) = reference::sine_cosine(&a, work, run)?;
        let up = reference::exponential(&b, work, run)?;
        let down = reference::exponential(&b.negate(), work, run)?;
        let sh = reference::scale(&up.subtract(&down, work)?, -1)?;
        let ch = reference::scale(&up.add(&down, work)?, -1)?;
        let denom = c.add(&ch, work)?;
        let target = Region {
            real: s.divide(&denom, work, run)?,
            imaginary: sh.divide(&denom, work, run)?,
        };
        let id = ctx.registry().function("tan").unwrap();
        let actual = enclose(ctx, id, &[point], bits)?;
        assert!(contains(&actual, &target));
        assert!(actual.narrower_than(bits as i64 - 8));
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision complex circular series"]
fn hyperbolic_functions_enclose_independent_rotated_circular_series() {
    with_ctx(|ctx| {
        let bits = 2_176;
        let work = bits + 112;
        let point = Region::exact(ctx, &rational(ctx, -5, 4), &rational(ctx, 3, 8));
        let rotated = Region {
            real: point.imaginary.negate(),
            imaginary: point.real.clone(),
        };
        // sinh(z)=-i sin(iz), cosh(z)=cos(iz); the reference evaluates
        // real exp and the circular series independently of the fast path.
        let sine = expected(Function::Sin, &rotated, work).unwrap();
        let sh = Region {
            real: sine.imaginary,
            imaginary: sine.real.negate(),
        };
        let ch = expected(Function::Cos, &rotated, work).unwrap();
        let run = ctx.run();
        let product = |a: &Ball, b: &Ball| a.multiply(b, work, run);
        let norm =
            product(&ch.real, &ch.real)?.add(&product(&ch.imaginary, &ch.imaginary)?, work)?;
        let th = Region {
            real: product(&sh.real, &ch.real)?
                .add(&product(&sh.imaginary, &ch.imaginary)?, work)?
                .divide(&norm, work, run)?,
            imaginary: product(&sh.imaginary, &ch.real)?
                .subtract(&product(&sh.real, &ch.imaginary)?, work)?
                .divide(&norm, work, run)?,
        };
        for (name, target) in [("sinh", sh), ("cosh", ch), ("tanh", th)] {
            let id = ctx.registry().function(name).unwrap();
            let actual = enclose(ctx, id, std::slice::from_ref(&point), bits)?;
            assert!(contains(&actual, &target), "{name}");
            assert!(actual.narrower_than(bits as i64 - 8), "{name}");
        }
        Ok(())
    });
}

fn quotient_reference(a: &Region, b: &Region, bits: u64, run: &Run) -> Region {
    let p = |x: &Ball, y: &Ball| x.multiply(y, bits, run).unwrap();
    let norm = p(&b.real, &b.real)
        .add(&p(&b.imaginary, &b.imaginary), bits)
        .unwrap();
    Region {
        real: p(&a.real, &b.real)
            .add(&p(&a.imaginary, &b.imaginary), bits)
            .unwrap()
            .divide(&norm, bits, run)
            .unwrap(),
        imaginary: p(&a.imaginary, &b.real)
            .subtract(&p(&a.real, &b.imaginary), bits)
            .unwrap()
            .divide(&norm, bits, run)
            .unwrap(),
    }
}

fn check_inverse_references(hyperbolic: bool) {
    with_ctx(|ctx| {
        let bits = 8_448;
        let work = bits + 128;
        for imaginary in [0, -1] {
            // This exact value is strictly inside all six principal ranges.
            let output = Region::exact(ctx, &rational(ctx, 3, 8), &rational(ctx, imaginary, 4));
            let rotated;
            let input = if hyperbolic {
                rotated = Region {
                    real: output.imaginary.negate(),
                    imaginary: output.real.clone(),
                };
                &rotated
            } else {
                &output
            };
            let mut sine = expected(Function::Sin, input, work).unwrap();
            let cosine = expected(Function::Cos, input, work).unwrap();
            let names = if hyperbolic {
                sine = Region {
                    real: sine.imaginary,
                    imaginary: sine.real.negate(),
                };
                ["arsinh", "arcosh", "artanh"]
            } else {
                ["arcsin", "arccos", "arctan"]
            };
            let tangent = quotient_reference(&sine, &cosine, work, ctx.run());
            // Independently enclose the forward images of an exact point;
            // their inverse boxes must contain the original point.
            for (name, argument) in names.into_iter().zip([sine, cosine, tangent]) {
                let actual = super::boxes::single(ctx, name, &argument, bits)?;
                assert!(
                    contains(&actual, &output),
                    "{name} misses the exact preimage"
                );
                assert!(actual.narrower_than(bits as i64 - 8), "{name} is too wide");
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent high-precision forward series"]
fn high_precision_inverse_circular_contains_exact_preimages() {
    check_inverse_references(false);
}

#[test]
#[ignore = "slow: independent high-precision forward series"]
fn high_precision_inverse_hyperbolic_contains_exact_preimages() {
    check_inverse_references(true);
}

#[test]
#[ignore = "slow: independent high-precision log, angle and exp series"]
fn high_precision_complex_power_encloses_the_principal_value() {
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

    with_ctx(|ctx| {
        let bits = 8_448;
        let work = bits + 128;
        let source = parse(ctx, "(5/4 + 3/8*I)^(3/8 + 5/8*I)");
        let ClosedEvaluation::Complex(parts) = evaluate_closed(ctx, source, bits)? else {
            panic!("expected a complex enclosure for the general power");
        };
        let [
            RealComponent::Enclosed(real),
            RealComponent::Enclosed(imaginary),
        ] = parts
        else {
            panic!("expected two nonrational components");
        };
        let actual = Region { real, imaginary };
        let base = Region::exact(ctx, &rational(ctx, 5, 4), &rational(ctx, 3, 8));
        let log = expected(Function::Log, &base, work).unwrap();
        let scale = |ball: &Ball, numerator: i64| {
            let factor = Region::exact(ctx, &rational(ctx, numerator, 8), &Rational::ZERO);
            ball.multiply(&factor.real, work, ctx.run())
        };
        let exponent = Region {
            real: scale(&log.real, 3)?.subtract(&scale(&log.imaginary, 5)?, work)?,
            imaginary: scale(&log.real, 5)?.add(&scale(&log.imaginary, 3)?, work)?,
        };
        // This reference uses the linear logarithm/angle series and the
        // older bounded Taylor sums, not the power's log or exp machinery.
        let reference = expected(Function::Exp, &exponent, work).unwrap();
        assert!(contains(&actual, &reference));
        assert!(actual.narrower_than(bits as i64 - 8));
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact endpoint powers of high-precision bounds"]
fn positive_binary_fractional_powers_bracket_the_exact_rational_power() {
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

    with_ctx(|ctx| {
        let base = parse(ctx, "5/4");
        for (bits, p, q) in [
            (200, 3, 8),
            (850, -3, 8),
            (850, 3, 8),
            (850, 1, 4),
            (850, 5, 16),
            (8_448, 3, 8),
            (8_448, -3, 8),
            (8_448, 1, 4),
            (8_448, 5, 16),
        ] {
            let power = ctx.power(base, ctx.rational(rational(ctx, p, q))?)?;
            let ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =
                evaluate_closed(ctx, power, bits)?
            else {
                panic!("expected a real enclosure for the positive power");
            };
            assert!(Region::real(ball.clone()).narrower_than(bits as i64 - 8));
            let lo = ball.midpoint().subtract(ball.radius())?;
            let hi = ball.midpoint().add(ball.radius())?;
            let exact = rational(ctx, 5, 4).power(p, ctx.run())?;
            assert!(lo > Dyadic::ZERO);
            assert!(lo.to_rational().power(q, ctx.run())? < exact);
            assert!(hi.to_rational().power(q, ctx.run())? > exact);
        }
        Ok(())
    });
}

fn fractional_powers_bracket(rows: &[(i64, i64, i64, i64, u64)]) {
    with_ctx(|ctx| {
        for &(num, den, p, q, bits) in rows {
            let base = rational(ctx, num, den);
            let value = ctx.power(
                ctx.rational(base.clone())?,
                ctx.rational(rational(ctx, p, q))?,
            )?;
            let ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =
                evaluate_closed(ctx, value, bits)?
            else {
                panic!("expected a real enclosure");
            };
            assert!(Region::real(ball.clone()).narrower_than(bits as i64 - 12));
            let lo = ball.midpoint().subtract(ball.radius())?;
            let hi = ball.midpoint().add(ball.radius())?;
            let exact = base.power(p, ctx.run())?;
            assert!(lo > Dyadic::ZERO);
            assert!(lo.to_rational().power(q, ctx.run())? <= exact);
            assert!(hi.to_rational().power(q, ctx.run())? >= exact);
        }
        Ok(())
    });
}

#[test]
fn positive_odd_fractional_powers_bracket_the_exact_rational_power() {
    fractional_powers_bracket(&[(5, 4, 1, 3, 768), (2, 11, -2, 3, 768)]);
}

#[test]
fn positive_fractional_powers_of_higher_roots_bracket_the_exact_rational_power() {
    fractional_powers_bracket(&[(3, 257, 2, 5, 768), (129, 7, 3, 7, 768)]);
}

#[test]
fn a_wide_cube_root_brackets_the_exact_rational_power() {
    fractional_powers_bracket(&[(5, 4, 1, 3, 8_448)]);
}

#[test]
fn a_wide_negative_fractional_power_brackets_the_exact_rational_power() {
    fractional_powers_bracket(&[(2, 11, -2, 3, 8_448)]);
}

fn products_enclose_the_exact_power(rows: &[(&str, i64, i64)]) {
    with_ctx(|ctx| {
        let bits = 8_448;
        for &(text, degree, expected) in rows {
            let ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =
                evaluate_closed(ctx, parse(ctx, text), bits)?
            else {
                panic!("expected a real enclosure");
            };
            let (lo, hi) = ball.enclosure();
            let exact = rational(ctx, expected, 1);
            assert!(Region::real(ball).narrower_than(bits as i64 - 12));
            assert!(lo.signum() > 0);
            assert!(lo.power(degree, ctx.run())? <= exact);
            assert!(hi.power(degree, ctx.run())? >= exact);
        }
        Ok(())
    });
}

#[test]
fn wide_products_of_square_roots_enclose_the_exact_power() {
    products_enclose_the_exact_power(&[("sqrt(5)*sqrt(7)", 2, 35)]);
}

#[test]
fn wide_products_of_unequal_roots_enclose_the_exact_power() {
    products_enclose_the_exact_power(&[("sqrt(5)*7^(1/4)", 4, 175)]);
}
