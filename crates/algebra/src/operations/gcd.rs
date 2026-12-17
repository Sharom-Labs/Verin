//! `gcd(a, b)`: the greatest common divisor of two polynomials over the
//! rationals, normalized like the integers' gcd: for `a = c_a * A` and
//! `b = c_b * B` with `A`, `B` primitive integer polynomials and
//! `c_a, c_b > 0`, the result is `gcd(c_a, c_b) * gcd(A, B)` with a positive
//! leading coefficient, where the gcd of two rationals is the gcd of the
//! numerators over the lcm of the denominators. So `gcd(2x + 2, 4x + 4)` is
//! `2x + 2`, `gcd(x/2, x/3)` is `x/6`, and `gcd(0, 0)` is `0`.
//!
//! With `I` in an argument the gcd is over the Gaussian rationals instead
//! (see `gaussian_gcd`): `gcd(x**2 + 1, x - I)` is `x - I`.
//!
//! Negative powers (rational functions) raise `NotPolynomial`.

use cedar_kernel::{Ctx, Error, Expr, Rational, Value};

use super::{split_guards, with_guards};
use crate::convert::{Builder, Generators, Mode, read_primitive, to_expression, to_polynomial};
use crate::error::invalid_arguments;
use crate::ring::{IntegerPolynomial, bezout, gcd, imaginary_unit, only_variable, to_rational};

pub(crate) fn gcd_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(left), Value::Expr(right)] = arguments else {
        return Err(invalid_arguments("gcd", "two expressions"));
    };
    let (left, mut guards) = split_guards(ctx, *left)?;
    let (right, right_guards) = split_guards(ctx, *right)?;
    guards.extend(right_guards);
    let (result, payload) = polynomial_gcd(ctx, left, right)?;
    let output = with_guards(ctx, result, &guards)?;
    if let Some(payload) = payload {
        crate::certificates::record(ctx, "gcd", &[left, right], output, "gcd_cofactors", payload)?;
    }
    Ok(Value::Expr(output))
}

/// The gcd, and while recording a `gcd_cofactors` payload.
fn polynomial_gcd(
    ctx: &Ctx<'_>,
    left: Expr,
    right: Expr,
) -> Result<(Expr, Option<Vec<Expr>>), Error> {
    let generators = Generators::of(ctx, &[left, right], Mode::Strict)?;
    if let Some(index) = imaginary_unit(ctx, &generators)? {
        return super::gaussian_gcd::gaussian_gcd(ctx, &generators, index, left, right);
    }
    let mut parts = read_primitive(ctx, &generators, &[left, right])?.into_iter();
    let (Some((a_content, a_primitive)), Some((b_content, b_primitive))) =
        (parts.next(), parts.next())
    else {
        return Err(crate::error::internal(
            "gcd read fewer than two polynomials",
        ));
    };
    let primitive_gcd: IntegerPolynomial = gcd(ctx, &a_primitive, &b_primitive)?;
    let content = rational_gcd(ctx, &a_content, &b_content)?;
    // The integer gcd of primitive polynomials is primitive.
    let result = Builder::new(ctx, &generators)?.integer(&content, &primitive_gcd)?;
    if !ctx.recording() || primitive_gcd.is_zero() {
        return Ok((result, None));
    }
    let a = to_polynomial(ctx, &generators, left)?;
    let b = to_polynomial(ctx, &generators, right)?;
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
    let run = ctx.run();
    let mut payload = vec![left, right, result];
    for side in [&a, &b] {
        let cofactor = side
            .divide_exact(&scaled, run)
            .map_err(crate::error::from_polynomial)?;
        payload.push(to_expression(ctx, &generators, &cofactor)?);
    }
    if let Some(index) = only_variable(&[&a_primitive, &b_primitive]) {
        let (s, t) = bezout(ctx, &a, &b, &scaled, index)?;
        payload.push(to_expression(ctx, &generators, &s)?);
        payload.push(to_expression(ctx, &generators, &t)?);
    }
    Ok((result, Some(payload)))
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
    Ok(Rational::new(numerator, lcm, run)?)
}
