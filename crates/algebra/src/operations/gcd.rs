//! `gcd(a, b)`: the greatest common divisor of two polynomials over the
//! rationals, normalized like the integers' gcd: for `a = c_a * A` and
//! `b = c_b * B` with `A`, `B` primitive integer polynomials and
//! `c_a, c_b > 0`, the result is `gcd(c_a, c_b) * gcd(A, B)` with a positive
//! leading coefficient, where the gcd of two rationals is the gcd of the
//! numerators over the lcm of the denominators. So `gcd(2x + 2, 4x + 4)` is
//! `2x + 2`, `gcd(x/2, x/3)` is `x/6`, and `gcd(0, 0)` is `0`.
//!
//! Negative powers (rational functions) raise `NotPolynomial`.

use cedar_kernel::{Ctx, Error, Expr, Integer, Rational, Value};

use super::{split_guards, with_guards};
use crate::convert::{Generators, Mode, to_expression, to_polynomial};
use crate::error::invalid_arguments;
use crate::ring::{IntegerPolynomial, gcd, primitive_form, to_rational};

pub(crate) fn gcd_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(left), Value::Expr(right)] = arguments else {
        return Err(invalid_arguments("gcd", "two expressions"));
    };
    let (left, mut guards) = split_guards(ctx, *left)?;
    let (right, right_guards) = split_guards(ctx, *right)?;
    guards.extend(right_guards);
    let result = polynomial_gcd(ctx, left, right)?;
    Ok(Value::Expr(with_guards(ctx, result, &guards)?))
}

pub(crate) fn polynomial_gcd(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<Expr, Error> {
    let generators = Generators::of(ctx, &[left, right], Mode::Strict)?;
    let a = to_polynomial(ctx, &generators, left)?;
    let b = to_polynomial(ctx, &generators, right)?;
    let (a_content, a_primitive) = primitive_form(ctx, &a)?;
    let (b_content, b_primitive) = primitive_form(ctx, &b)?;
    let primitive_gcd: IntegerPolynomial = gcd(ctx, &a_primitive, &b_primitive)?;
    let content = rational_gcd(ctx, &a_content, &b_content)?;
    // The integer gcd of primitive polynomials is primitive.
    let scaled = to_rational(ctx, &primitive_gcd)?
        .multiply(
            &cedar_polynomials::MultivariateRationalPolynomial::constant(
                generators.count(),
                cedar_polynomials::MonomialOrder::Lexicographic,
                content,
            ),
            ctx.run(),
        )
        .map_err(crate::error::from_polynomial)?;
    to_expression(ctx, &generators, &scaled)
}

/// `gcd(p/q, r/s) = gcd(p, r) / lcm(q, s)` for nonnegative rationals;
/// `gcd(0, t) = t`.
fn rational_gcd(ctx: &Ctx<'_>, left: &Rational, right: &Rational) -> Result<Rational, Error> {
    let run = ctx.run();
    if left.is_zero() {
        return Ok(right.clone());
    }
    if right.is_zero() {
        return Ok(left.clone());
    }
    let numerator = left.numerator().gcd(right.numerator(), run)?;
    let denominator_gcd = left.denominator().gcd(right.denominator(), run)?;
    let lcm = left
        .denominator()
        .divide_floor(&denominator_gcd, run)?
        .0
        .multiply(right.denominator(), run)?;
    let _ = Integer::ONE;
    Ok(Rational::new(numerator, lcm, run)?)
}
