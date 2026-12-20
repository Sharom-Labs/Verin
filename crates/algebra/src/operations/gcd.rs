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

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, Rational, Value};

use super::{split_guards, with_guards};
use crate::convert::{
    Builder, Exponent, Generators, Mode, exponent, read_primitive, to_expression, to_polynomial,
};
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
    if !ctx.recording()
        && let Some(result) = shared_factor(ctx, &generators, left, right)?
    {
        return Ok((result, None));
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
            &verin_polynomials::MultivariateRationalPolynomial::constant(
                generators.count(),
                verin_polynomials::MonomialOrder::Lexicographic,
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

/// For `d·a^m` and `d·b^n` with nonassociate affine bases, no factor of
/// either primitive base can divide the other. Read the bases before
/// expanding their powers, and expand the shared product only as output.
// Keep the uncommon factored-input path out of the expanded-polynomial path.
#[inline(never)]
fn shared_factor(
    ctx: &Ctx<'_>,
    generators: &Generators,
    left: Expr,
    right: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments: &[a, b],
    } = ctx.view(left)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let NodeView::Call {
        function,
        arguments: &[c, d],
    } = ctx.view(right)?
    else {
        return Ok(None);
    };
    if function != BuiltinFunction::Multiply.id() {
        return Ok(None);
    }
    let (common, left_factor, right_factor) = if a == c {
        (a, b, d)
    } else if a == d {
        (a, b, c)
    } else if b == c {
        (b, a, d)
    } else if b == d {
        (b, a, c)
    } else {
        return Ok(None);
    };
    // Skip this path unless it avoids expanding a power on both sides.
    let Some((left_base, m)) = positive_power(ctx, left_factor)? else {
        return Ok(None);
    };
    let Some((right_base, n)) = positive_power(ctx, right_factor)? else {
        return Ok(None);
    };
    let mut parts = read_primitive(ctx, generators, &[left_base, right_base])?.into_iter();
    let ((a_content, a_primitive), (b_content, b_primitive)) = (
        parts.next().expect("left base"),
        parts.next().expect("right base"),
    );
    if a_primitive.total_degree() != Some(1) || b_primitive.total_degree() != Some(1) {
        return Ok(None);
    }
    if positive_leading(a_primitive) == positive_leading(b_primitive) {
        return Ok(None);
    }
    let (common_content, common_primitive) = read_primitive(ctx, generators, &[common])?.remove(0);
    let run = ctx.run();
    let scale = rational_gcd(ctx, &a_content.power(m, run)?, &b_content.power(n, run)?)?;
    let content = common_content.multiply(&scale, run)?;
    Ok(Some(
        Builder::new(ctx, generators)?.integer(&content, &positive_leading(common_primitive))?,
    ))
}

fn positive_power(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Expr, i64)>, Error> {
    if let NodeView::Call {
        function,
        arguments: &[base, power],
    } = ctx.view(e)?
        && function == BuiltinFunction::Power.id()
        && let Exponent::Natural(n) = exponent(ctx, power)?
        && let Ok(n) = u32::try_from(n)
        && n > 1
    {
        return Ok(Some((base, i64::from(n))));
    }
    Ok(None)
}

fn positive_leading(p: IntegerPolynomial) -> IntegerPolynomial {
    if p.leading_term().is_some_and(|(_, c)| c.is_negative()) {
        p.negate()
    } else {
        p
    }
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
