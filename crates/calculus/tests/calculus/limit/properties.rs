//! Properties: the limit of a continuous expression is its value; the
//! limit of a product of expressions with finite limits is the product of
//! the limits; one-sided limits onto a cut along the reals are the
//! principal value there.

use crate::engine::*;

use super::limit_in;
use crate::support::{parse, text, with_plain_ctx};

/// A deterministic stream of small integers.
struct Numbers(u64);

impl Numbers {
    fn next(&mut self, below: u64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % below) as i64
    }
}

const PIECES: [&str; 8] = [
    "x",
    "x**2 + 1",
    "exp(x)",
    "cos(x)",
    "sin(2*x)",
    "x**3 - x",
    "exp(-x**2)",
    "log(x**2 + 3)",
];

fn random_expression(numbers: &mut Numbers) -> String {
    let a = PIECES[numbers.next(PIECES.len() as u64) as usize];
    let b = PIECES[numbers.next(PIECES.len() as u64) as usize];
    let c = numbers.next(7) - 3;
    format!("({a})*({b}) + {c}*({a})")
}

fn continuous_values(seed: u64, count: usize) {
    let mut numbers = Numbers(seed);
    for _ in 0..count {
        let input = random_expression(&mut numbers);
        let point = format!("{}/{}", numbers.next(9) - 4, numbers.next(3) + 1);
        with_plain_ctx(|ctx| {
            let got = limit_in(ctx, &input, &point, LimitSide::Both)?;
            let value = ctx.substitute(
                parse(ctx, &input),
                &[(parse(ctx, "x"), parse(ctx, &point))],
                SubstituteOptions::default(),
            )?;
            let value = ctx.force(value)?;
            assert_eq!(got, value, "{input} at {point}: {}", text(ctx, got));
            Ok(())
        });
    }
}

#[test]
fn the_limit_of_a_continuous_expression_is_its_value() {
    let _test = verin_test_support::start();
    continuous_values(7, 4);
}

#[test]
#[ignore = "slow: forty random expressions, about 6 ms"]
fn the_limit_of_a_continuous_expression_is_its_value_more_often() {
    continuous_values(11, 40);
}

fn products(factors: &[&str]) {
    for (i, f) in factors.iter().enumerate() {
        for g in &factors[i..] {
            with_plain_ctx(|ctx| {
                let point = "0";
                let side = LimitSide::Right;
                let product = limit_in(ctx, &format!("({f})*({g})"), point, side)?;
                let separate = ctx.multiply(
                    limit_in(ctx, f, point, side)?,
                    limit_in(ctx, g, point, side)?,
                )?;
                assert_eq!(product, separate, "{f} times {g}");
                Ok(())
            });
        }
    }
}

#[test]
fn the_limit_of_a_product_is_the_product_of_limits() {
    let _test = verin_test_support::start();
    products(&["sin(x)/x", "(x**2 - 4)/(x - 2)"]);
}

#[test]
#[ignore = "slow: ten products, about 3 ms"]
fn the_limit_of_a_product_is_the_product_of_limits_for_more_factors() {
    products(&[
        "sin(x)/x",
        "(x**2 - 4)/(x - 2)",
        "(exp(x) - 1)/x",
        "x*log(x)",
    ]);
}

#[test]
fn one_sided_limits_onto_a_cut_are_the_principal_value() {
    let _test = verin_test_support::start();
    for a in ["-1", "-2", "-1/3", "-5"] {
        for side in [LimitSide::Left, LimitSide::Right] {
            with_plain_ctx(|ctx| {
                let got = limit_in(ctx, "log(x)", a, side)?;
                let value = ctx.construct_builtin(BuiltinFunction::Log, &[parse(ctx, a)])?;
                assert_eq!(got, value, "log(x) at {a} {side:?}");
                Ok(())
            });
        }
    }
}
