//! Parameter-complete real quadratic denominators. Split on degree and
//! discriminant directly instead of solving for a parameter of the
//! residue resultant. A repeated pole can be handled without deciding
//! which parameter caused the discriminant to vanish.

use verin_kernel::{BuiltinFunction as B, Error, Expr};

use crate::{
    build::{Builder, Expressible, polynomial},
    cases::choose,
    field::{Field, ParameterField, ParameterFraction as K},
    operation::Integrator,
    polynomial::{self as poly, Polynomial},
    reading::Fraction,
};

pub(crate) fn integrate(
    i: &Integrator<'_, '_>,
    b: &Builder<'_, '_>,
    k: &ParameterField<'_, '_>,
    input: Expr,
    f: &Fraction,
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let zero = b.integer(0)?;
    let d = &f.denominator;
    let a = d.coefficient(k, 2);
    let h = d.coefficient(k, 1);
    let c = d.coefficient(k, 0);
    let a_nonzero = ctx.construct_builtin(B::NotEqual, &[k.expression(b, &a)?, zero])?;
    let q = polynomial(k, b, d, b.variable)?;
    let p = &f.numerator;
    let candidate = choose(
        ctx,
        a_nonzero,
        || quadratic(b, k, p, d, q, &a, &h, &c),
        || {
            let h_expr = k.expression(b, &h)?;
            let c_expr = k.expression(b, &c)?;
            let h_nonzero = ctx.construct_builtin(B::NotEqual, &[h_expr, zero])?;
            choose(
                ctx,
                h_nonzero,
                || {
                    let linear = Polynomial::new(k, vec![c.clone(), h.clone()]);
                    let (p, r) = poly::divide_with_remainder(k, p, &linear)?;
                    let primitive = polynomial(k, b, &poly::antiderivative(k, &p)?, b.variable)?;
                    let residue = k.expression(b, &k.divide(&r.coefficient(k, 0), &h)?)?;
                    let log = b.logarithm(polynomial(k, b, &linear, b.variable)?, true)?;
                    b.add(&[primitive, ctx.multiply(residue, log)?])
                },
                || {
                    if c_expr == zero {
                        // This branch has no points in the original domain.
                        Ok(zero)
                    } else {
                        b.divide(
                            polynomial(k, b, &poly::antiderivative(k, p)?, b.variable)?,
                            c_expr,
                        )
                    }
                },
            )
        },
    )?;
    let defined = ctx.construct_builtin(B::NotEqual, &[q, zero])?;
    let answer = i.with_derivative_guards(ctx.guarded(candidate, &[defined])?)?;
    if i.checked_candidate(input, answer)? {
        Ok(Some(answer))
    } else {
        Ok(None)
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the source denominator and all three coefficients are needed for discriminant reduction"
)]
fn quadratic(
    b: &Builder<'_, '_>,
    k: &ParameterField<'_, '_>,
    p: &Polynomial<K>,
    d: &Polynomial<K>,
    q: Expr,
    a: &K,
    h: &K,
    c: &K,
) -> Result<Expr, Error> {
    let ctx = b.ctx;
    let zero = b.integer(0)?;
    let (p, r) = poly::divide_with_remainder(k, p, d)?;
    let primitive = polynomial(k, b, &poly::antiderivative(k, &p)?, b.variable)?;
    let twice_a = k.multiply(a, &k.integer(2)?)?;
    let weight = k.divide(&r.coefficient(k, 1), &twice_a)?;
    let rest = k.subtract(&r.coefficient(k, 0), &k.multiply(&weight, h)?)?;
    let log = if k.is_zero(&weight) {
        zero
    } else {
        ctx.multiply(k.expression(b, &weight)?, b.logarithm(q, true)?)?
    };
    if k.is_zero(&rest) {
        return b.add(&[primitive, log]);
    }
    let delta = k.subtract(
        &k.multiply(h, h)?,
        &k.multiply(&k.multiply(a, c)?, &k.integer(4)?)?,
    )?;
    let delta = k.expression(b, &delta)?;
    let z = b.add(&[
        ctx.multiply(k.expression(b, &twice_a)?, b.variable)?,
        k.expression(b, h)?,
    ])?;
    // Q = (z²-Δ)/(4a), dx = dz/(2a), so integrate 2/(z²-Δ).
    let positive = ctx.construct_builtin(B::Greater, &[delta, zero])?;
    let negative = ctx.construct_builtin(B::Less, &[delta, zero])?;
    let reciprocal = choose(
        ctx,
        positive,
        || {
            let root = b.square_root(delta)?;
            let minus_root = b.multiply(&[b.integer(-1)?, root])?;
            let low = b.logarithm(b.add(&[z, minus_root])?, true)?;
            let high = b.logarithm(b.add(&[z, root])?, true)?;
            b.divide(b.add(&[low, ctx.multiply(b.integer(-1)?, high)?])?, root)
        },
        || {
            choose(
                ctx,
                negative,
                || {
                    let root = b.square_root(ctx.multiply(b.integer(-1)?, delta)?)?;
                    b.divide(
                        ctx.multiply(b.integer(2)?, b.function("arctan", b.divide(z, root)?)?)?,
                        root,
                    )
                },
                || b.divide(b.integer(-2)?, z),
            )
        },
    )?;
    b.add(&[
        primitive,
        log,
        ctx.multiply(k.expression(b, &rest)?, reciprocal)?,
    ])
}
