//! Reduction for a polynomial times a half-integer power of a real
//! quadratic Q = a x²+b x+c. Write the polynomial in z = 2ax+b and
//! replace z² by 4aQ+Δ. Odd terms then use dQ=z dx. Even terms use
//! D(z Q^(j−1/2))=4aj Q^(j−1/2)+(j−1/2)Δ Q^(j−3/2).

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Truth};
use verin_rewriting::decide_condition;

use crate::{
    build::{Builder, Expressible, polynomial},
    dependence::Dependence,
    field::{Field, ParameterField},
    operation::Integrator,
    polynomial::{self as poly, Polynomial},
    reading,
};

use super::Power;

const MAX_POLYNOMIAL: usize = 10;

pub(super) fn integrate(
    i: &Integrator<'_, '_>,
    e: Expr,
    powers: &[Power],
) -> Result<Option<Expr>, Error> {
    let ctx = i.ctx;
    let factors = match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&e),
    };
    let Some(p) = powers
        .iter()
        .find(|p| p.denominator == 2 && factors.contains(&p.expression))
    else {
        return Ok(None);
    };
    let b = i.builder(vec![])?;
    let multiplier = b.multiply(
        &factors
            .iter()
            .copied()
            .filter(|&f| f != p.expression)
            .collect::<Vec<_>>(),
    )?;
    let mut dependence = Dependence::new(i.variable);
    let (Some(mut parameters), Some(extra)) = (
        reading::parameters(ctx, &mut dependence, p.base)?,
        reading::parameters(ctx, &mut dependence, multiplier)?,
    ) else {
        return Ok(None);
    };
    parameters.extend(extra);
    parameters.sort_by(|a, b| ctx.compare(*a, *b));
    parameters.dedup();
    if parameters.len() > 6 {
        return Ok(None);
    }
    let b = i.builder(parameters)?;
    if !b.real {
        return Ok(None);
    }
    let k = ParameterField::new(ctx, b.parameters.len());
    let q = reading::read(&k, &dependence, &b.parameters, p.base)?;
    let f = reading::read(&k, &dependence, &b.parameters, multiplier)?;
    if q.numerator.degree() != Some(2)
        || q.denominator.degree() != Some(0)
        || f.numerator.degree_or_zero() > MAX_POLYNOMIAL
        || f.denominator.degree() != Some(0)
    {
        return Ok(None);
    }
    let normalize = |numerator, denominator: &Polynomial<_>| {
        poly::scale(&k, numerator, &k.inverse(&denominator.coefficient(&k, 0))?)
    };
    let q = normalize(&q.numerator, &q.denominator)?;
    let f = normalize(&f.numerator, &f.denominator)?;
    let [c, h, a] = [
        q.coefficient(&k, 0),
        q.coefficient(&k, 1),
        q.coefficient(&k, 2),
    ];
    let degree = (p.numerator + 1) / 2;
    let v = Reduction {
        b: &b,
        field: &k,
        held: i.unevaluated(e)?,
        f: &f,
        degree,
    };
    let a_expr = k.expression(&b, &a)?;
    let zero = b.integer(0)?;
    let nonzero_a = ctx.construct_builtin(B::NotEqual, &[a_expr, zero])?;
    let answer = choose(
        ctx,
        nonzero_a,
        || v.quadratic(p.base, &a, &h, &c),
        || v.linear(&h, &c),
    )?;
    // Pointwise on the real positive-base region. Derivative cuts on
    // branches stay local, especially when a changes sign or vanishes.
    let positive = ctx.construct_builtin(B::Greater, &[p.base, zero])?;
    let answer = i.with_derivative_guards(ctx.guarded(answer, &[positive])?)?;
    if i.checked_candidate(e, answer)? {
        Ok(Some(answer))
    } else {
        Ok(None)
    }
}

use crate::field::ParameterFraction as K;
struct Reduction<'a, 'c, 'w> {
    b: &'a Builder<'c, 'w>,
    field: &'a ParameterField<'c, 'w>,
    held: Expr,
    f: &'a Polynomial<K>,
    degree: i64,
}

impl Reduction<'_, '_, '_> {
    /// f((z-h)/s) over the coefficient field.
    fn shift(&self, h: &K, s: &K) -> Result<Polynomial<K>, Error> {
        let k = self.field;
        let inverse = k.inverse(s)?;
        let linear = Polynomial::new(k, vec![k.negate(&k.multiply(h, &inverse)?)?, inverse]);
        let mut sum = Polynomial::zero();
        for c in self.f.coefficients().iter().rev() {
            sum = poly::add(
                k,
                &poly::multiply(k, &sum, &linear)?,
                &Polynomial::constant(k, c.clone()),
            )?;
        }
        Ok(sum)
    }

    fn linear(&self, h: &K, c: &K) -> Result<Expr, Error> {
        let (b, k) = (self.b, self.field);
        let ctx = b.ctx;
        let h_expr = k.expression(b, h)?;
        let c_expr = k.expression(b, c)?;
        let nonzero = ctx.construct_builtin(B::NotEqual, &[h_expr, b.integer(0)?])?;
        choose(
            ctx,
            nonzero,
            || {
                let q = b.add(&[ctx.multiply(h_expr, b.variable)?, c_expr])?;
                let p = self.shift(c, h)?;
                let mut terms = Vec::new();
                for (j, c) in p.coefficients().iter().enumerate() {
                    if !k.is_zero(c) {
                        let power = 2 * (j as i64 + self.degree) + 1;
                        terms.push(
                            b.multiply(&[k.expression(b, c)?, self.primitive_power(q, power)?])?,
                        );
                    }
                }
                b.divide(b.add(&terms)?, h_expr)
            },
            || {
                if c_expr == b.integer(0)? && self.degree <= 0 {
                    return Ok(self.held);
                }
                let mut coefficients = vec![k.zero()];
                for (j, c) in self.f.coefficients().iter().enumerate() {
                    coefficients.push(k.divide(c, &k.integer(j as i64 + 1)?)?);
                }
                let primitive = Polynomial::new(k, coefficients);
                b.multiply(&[
                    polynomial(k, b, &primitive, b.variable)?,
                    self.power(c_expr, 2 * self.degree - 1)?,
                ])
            },
        )
    }

    fn quadratic(&self, q: Expr, a: &K, h: &K, c: &K) -> Result<Expr, Error> {
        let (b, k) = (self.b, self.field);
        let ctx = b.ctx;
        let twice_a = k.multiply(&k.integer(2)?, a)?;
        let four_a = k.multiply(&k.integer(4)?, a)?;
        let delta = k.subtract(&k.multiply(h, h)?, &k.multiply(&four_a, c)?)?;
        let z = b.add(&[
            ctx.multiply(k.expression(b, &twice_a)?, b.variable)?,
            k.expression(b, h)?,
        ])?;
        let shifted = self.shift(h, &twice_a)?;
        let square = Polynomial::new(k, vec![delta.clone(), four_a.clone()]);
        let mut even = Polynomial::zero();
        let mut odd = Polynomial::zero();
        for (j, c) in shifted.coefficients().iter().enumerate() {
            if !k.is_zero(c) {
                let term = poly::scale(k, &poly::power(k, &square, (j / 2) as u32)?, c)?;
                let collect = if j.is_multiple_of(2) {
                    &mut even
                } else {
                    &mut odd
                };
                *collect = poly::add(k, collect, &term)?;
            }
        }
        let mut terms = Vec::new();
        for (j, c) in odd.coefficients().iter().enumerate() {
            if !k.is_zero(c) {
                terms.push(b.multiply(&[
                    k.expression(b, c)?,
                    self.primitive_power(q, 2 * (j as i64 + self.degree) + 1)?,
                ])?);
            }
        }
        let scale = k.expression(b, &four_a)?;
        let delta = k.expression(b, &delta)?;
        let a = k.expression(b, a)?;
        let has_even = !even.is_zero();
        if has_even {
            let nonzero = ctx.construct_builtin(B::NotEqual, &[delta, b.integer(0)?])?;
            terms.push(choose(
                ctx,
                nonzero,
                || self.even(q, z, a, scale, delta, &even, false),
                || self.even(q, z, a, scale, delta, &even, true),
            )?);
        }
        b.add(&terms)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "the quadratic and its three scalars are shared by every recurrence term"
    )]
    fn even(
        &self,
        q: Expr,
        z: Expr,
        a: Expr,
        scale: Expr,
        delta: Expr,
        coefficients: &Polynomial<K>,
        repeated: bool,
    ) -> Result<Expr, Error> {
        let (b, k) = (self.b, self.field);
        let mut result = Vec::new();
        for (s, c) in coefficients.coefficients().iter().enumerate() {
            if k.is_zero(c) {
                continue;
            }
            let mut j = s as i64 + self.degree;
            let mut weight = k.expression(b, c)?;
            while j != 0 {
                let (power, divisor, next_factor, next) = if j > 0 || repeated {
                    let p = 2 * j - 1;
                    (
                        p,
                        b.multiply(&[scale, b.integer(j)?])?,
                        b.divide(b.multiply(&[b.integer(-p)?, delta])?, b.integer(2)?)?,
                        j - 1,
                    )
                } else {
                    let p = 2 * j + 1;
                    (
                        p,
                        b.divide(b.multiply(&[b.integer(p)?, delta])?, b.integer(2)?)?,
                        b.multiply(&[b.integer(-j - 1)?, scale])?,
                        j + 1,
                    )
                };
                weight = b.divide(weight, divisor)?;
                result.push(b.multiply(&[weight, z, self.power(q, power)?])?);
                if repeated || j == -1 {
                    weight = b.integer(0)?;
                    break;
                }
                weight = b.multiply(&[weight, next_factor])?;
                j = next;
            }
            if weight != b.integer(0)? {
                result.push(b.multiply(&[weight, self.base(q, z, a, delta, repeated)?])?);
            }
        }
        b.add(&result)
    }

    fn base(&self, q: Expr, z: Expr, a: Expr, delta: Expr, repeated: bool) -> Result<Expr, Error> {
        let b = self.b;
        let ctx = b.ctx;
        let zero = b.integer(0)?;
        if repeated {
            return b.divide(b.multiply(&[b.square_root(q)?, b.logarithm(q, false)?])?, z);
        }
        let upward = ctx.construct_builtin(B::Greater, &[a, zero])?;
        choose(
            ctx,
            upward,
            || {
                b.divide(
                    b.logarithm(
                        b.add(&[
                            z,
                            b.multiply(&[b.integer(2)?, b.square_root(a)?, b.square_root(q)?])?,
                        ])?,
                        true,
                    )?,
                    b.square_root(a)?,
                )
            },
            || {
                b.divide(
                    b.multiply(&[
                        b.integer(-1)?,
                        b.function("arcsin", b.divide(z, b.square_root(delta)?)?)?,
                    ])?,
                    b.square_root(b.multiply(&[b.integer(-1)?, a])?)?,
                )
            },
        )
    }

    fn power(&self, q: Expr, twice: i64) -> Result<Expr, Error> {
        let b = self.b;
        let exponent = b.divide(b.integer(twice)?, b.integer(2)?)?;
        b.ctx.power(q, exponent)
    }

    fn primitive_power(&self, q: Expr, twice: i64) -> Result<Expr, Error> {
        let b = self.b;
        b.divide(
            b.multiply(&[b.integer(2)?, self.power(q, twice)?])?,
            b.integer(twice)?,
        )
    }
}

fn choose(
    ctx: &Ctx<'_>,
    condition: Expr,
    yes: impl FnOnce() -> Result<Expr, Error>,
    no: impl FnOnce() -> Result<Expr, Error>,
) -> Result<Expr, Error> {
    match decide_condition(ctx, condition)? {
        Truth::True => yes(),
        Truth::False => no(),
        Truth::Unknown | Truth::UnknownWith(_) => ctx.construct_builtin(
            B::Piecewise,
            &[
                yes()?,
                condition,
                no()?,
                ctx.construct_builtin(B::True, &[])?,
            ],
        ),
    }
}
