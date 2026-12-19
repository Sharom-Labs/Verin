//! Chebyshev's elementary binomial differentials. After u=x^n, the
//! remaining differential is u^(q-1)(a+b*u)^p du/n, q=(m+1)/n.
//! An integer p, q, or p+q makes one of three power coordinates rational.

use verin_kernel::{BuiltinFunction as B, Error, ErrorKind, Expr, NodeView, Rational, Truth};
use verin_rewriting::{decide_condition, is_complete, substitute_exact};

use crate::{
    build::Builder,
    cases::choose,
    dependence::Dependence,
    field::{Field, RationalField},
    operation::{Integrator, Method},
};

fn args(ctx: &verin_kernel::Ctx<'_>, e: Expr, id: B) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == id.id() => arguments.to_vec(),
        _ => vec![e],
    })
}

fn exponent(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Rational>, Error> {
    let r = match b.ctx.view(e)? {
        NodeView::Integer(n) => Rational::from_integer(n.clone()),
        NodeView::Rational(r) => r.clone(),
        _ => return Ok(None),
    };
    Ok((r
        .numerator()
        .to_i64()
        .is_some_and(|n| n.unsigned_abs() <= 32)
        && r.denominator().to_i64().is_some_and(|d| d <= 8))
    .then_some(r))
}

fn power(b: &Builder<'_, '_>, e: Expr) -> Result<Option<(Expr, Rational)>, Error> {
    if let NodeView::Call {
        function,
        arguments: &[base, p],
    } = b.ctx.view(e)?
        && function == B::Power.id()
    {
        Ok(exponent(b, p)?.map(|p| (base, p)))
    } else {
        Ok(Some((e, RationalField { ctx: b.ctx }.one())))
    }
}

struct Binomial {
    a: Expr,
    b: Expr,
    scale: Expr,
    m: Rational,
    n: Rational,
    p: Rational,
}

fn recognize(i: &Integrator<'_, '_>, e: Expr) -> Result<Option<Binomial>, Error> {
    let b = i.builder(vec![])?;
    let ctx = b.ctx;
    let k = RationalField { ctx };
    let mut dep = Dependence::new(i.variable);
    let mut monomial = k.zero();
    let mut scale = vec![];
    let mut found = None;
    for factor in args(ctx, e, B::Multiply)? {
        if !dep.mentions(ctx, factor)? {
            scale.push(factor);
            continue;
        }
        let Some((base, p)) = power(&b, factor)? else {
            return Ok(None);
        };
        if base == i.variable {
            monomial = k.add(&monomial, &p)?;
            continue;
        }
        let terms = args(ctx, base, B::Add)?;
        if terms.len() != 2 || found.is_some() {
            return Ok(None);
        }
        let [mut constant, mut variable] = [terms[0], terms[1]];
        if dep.mentions(ctx, constant)? {
            std::mem::swap(&mut constant, &mut variable);
        }
        if dep.mentions(ctx, constant)? {
            return Ok(None);
        }
        let mut slope = vec![];
        let mut n = None;
        for f in args(ctx, variable, B::Multiply)? {
            if !dep.mentions(ctx, f)? {
                slope.push(f);
                continue;
            }
            let Some((base, exponent)) = power(&b, f)? else {
                return Ok(None);
            };
            if base != i.variable || n.replace(exponent).is_some() {
                return Ok(None);
            }
        }
        let Some(n) = n else {
            return Ok(None);
        };
        found = Some((constant, b.multiply(&slope)?, n, p));
    }
    let Some((a, slope, n, p)) = found else {
        return Ok(None);
    };
    if n.is_zero() || !i.is_real(a)? || !i.is_real(slope)? {
        return Ok(None);
    }
    Ok(Some(Binomial {
        a,
        b: slope,
        scale: b.multiply(&scale)?,
        m: monomial,
        n,
        p,
    }))
}

pub(super) fn integrate(i: &Integrator<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let Some(f) = recognize(i, e)? else {
        return Ok(None);
    };
    let ctx = i.ctx;
    let b = i.builder(vec![])?;
    let k = RationalField { ctx };
    let q = k.divide(&k.add(&f.m, &k.one())?, &f.n)?;
    let sum = k.add(&f.p, &q)?;
    let small = |r: &Rational| {
        r.numerator()
            .to_i64()
            .is_some_and(|n| n.unsigned_abs() <= 32)
    };
    if !small(&q) || !small(&sum) || !(f.p.is_integer() || q.is_integer() || sum.is_integer()) {
        return Ok(None);
    }
    let zero = b.integer(0)?;
    let positive = ctx.construct_builtin(B::Greater, &[i.variable, zero])?;
    let int_powers = f.m.is_integer() && f.n.is_integer();
    let needs_positive = !int_powers || !q.is_integer();
    let answer = if !needs_positive || decide_condition(ctx, positive)? == Truth::True {
        f.solve(i, i.variable, f.b, f.scale, &q, &sum)?
    } else if int_powers {
        let reflected = ctx.multiply(b.integer(-1)?, i.variable)?;
        let signed = |coefficient, exponent: &Rational, offset| -> Result<_, Error> {
            let even = (exponent.numerator().to_i64().unwrap_or(0) + offset) % 2 == 0;
            if even {
                Ok(coefficient)
            } else {
                ctx.multiply(b.integer(-1)?, coefficient)
            }
        };
        let left = f.solve(
            i,
            reflected,
            signed(f.b, &f.n, 0)?,
            signed(f.scale, &f.m, 1)?,
            &q,
            &sum,
        )?;
        let right = f.solve(i, i.variable, f.b, f.scale, &q, &sum)?;
        match (right, left) {
            (Some(right), Some(left)) => Some(ctx.guarded(
                choose(ctx, positive, || Ok(right), || Ok(left))?,
                &[ctx.construct_builtin(B::NotEqual, &[i.variable, zero])?],
            )?),
            _ => None,
        }
    } else {
        // A fractional power of `x` is real only for `x > 0`: the answer
        // holds there, as a chart's holds where its radicand is positive.
        f.solve(i, i.variable, f.b, f.scale, &q, &sum)?
            .map(|answer| ctx.guarded(answer, &[positive]))
            .transpose()?
    };
    let Some(answer) = answer else {
        return Ok(None);
    };
    let answer = i.with_derivative_guards(answer)?;
    Ok(i.checked_candidate(e, answer)?.then_some(answer))
}

impl Binomial {
    fn solve(
        &self,
        i: &Integrator<'_, '_>,
        x: Expr,
        slope: Expr,
        scale: Expr,
        q: &Rational,
        sum: &Rational,
    ) -> Result<Option<Expr>, Error> {
        let ctx = i.ctx;
        let b = i.builder(vec![])?;
        let k = RationalField { ctx };
        let zero = b.integer(0)?;
        let one = k.one();
        let pow = |x, r: &Rational| ctx.power(x, b.rational(r)?);
        let int_pow = |x, n| ctx.power(x, b.integer(n)?);
        let sub = |x, y| b.add(&[x, ctx.multiply(b.integer(-1)?, y)?]);
        let t = super::coordinate(ctx, 4, true)?;
        let u = pow(x, &self.n)?;
        let base = b.add(&[self.a, ctx.multiply(slope, u)?])?;
        let (at, differential, inverse_coefficient) = if q.is_integer() {
            let d = self.p.denominator().to_i64().unwrap_or(0);
            let v = b.divide(sub(int_pow(t, d)?, self.a)?, slope)?;
            (
                pow(base, &k.divide(&one, &k.integer(d)?)?)?,
                b.multiply(&[
                    b.divide(b.integer(d)?, slope)?,
                    pow(v, &k.subtract(q, &one)?)?,
                    int_pow(t, self.p.numerator().to_i64().unwrap_or(0) + d - 1)?,
                ])?,
                slope,
            )
        } else if self.p.is_integer() {
            let Some(d @ 1..=16) = q.denominator().to_i64() else {
                return Ok(None);
            };
            let Some(qn @ -32..=32) = q.numerator().to_i64() else {
                return Ok(None);
            };
            let v = int_pow(t, d)?;
            (
                pow(x, &k.divide(&self.n, &k.integer(d)?)?)?,
                b.multiply(&[
                    b.integer(d)?,
                    int_pow(t, qn - 1)?,
                    pow(b.add(&[self.a, ctx.multiply(slope, v)?])?, &self.p)?,
                ])?,
                zero,
            )
        } else {
            let d = self.p.denominator().to_i64().unwrap_or(0);
            let denominator = sub(int_pow(t, d)?, slope)?;
            let v = b.divide(self.a, denominator)?;
            (
                pow(
                    b.add(&[b.divide(self.a, u)?, slope])?,
                    &k.divide(&one, &k.integer(d)?)?,
                )?,
                b.multiply(&[
                    b.integer(-d)?,
                    self.a,
                    pow(v, &k.subtract(sum, &one)?)?,
                    int_pow(t, self.p.numerator().to_i64().unwrap_or(0) + d - 1)?,
                    int_pow(denominator, -2)?,
                ])?,
                self.a,
            )
        };
        let (body, guards) = match ctx.view(differential)? {
            NodeView::Guarded { value, conditions } => (value, conditions.to_vec()),
            _ => (differential, vec![]),
        };
        let lower = Integrator {
            ctx,
            variable: t,
            method: Method::Algorithms,
            rubi_depth: None,
            citations: Default::default(),
            partial_guards: None,
        };
        let Some(primitive) = lower.solve(body, 0)? else {
            return Ok(None);
        };
        if !is_complete(ctx, primitive)? {
            return Ok(None);
        }
        let primitive = ctx.guarded(primitive, &guards)?;
        let mut result = b.multiply(&[
            b.divide(scale, b.rational(&self.n)?)?,
            substitute_exact(ctx, primitive, &[(t, at)])?,
        ])?;
        if inverse_coefficient != zero {
            let nonzero = ctx.construct_builtin(B::NotEqual, &[inverse_coefficient, zero])?;
            result = choose(
                ctx,
                nonzero,
                || Ok(result),
                || {
                    let (coefficient, power) = if q.is_integer() {
                        (self.a, self.m.clone())
                    } else {
                        (slope, k.add(&self.m, &k.multiply(&self.n, &self.p)?)?)
                    };
                    let raised = k.add(&power, &one)?;
                    let v = if raised.is_zero() {
                        b.logarithm(x, true)?
                    } else {
                        b.divide(pow(x, &raised)?, b.rational(&raised)?)?
                    };
                    b.multiply(&[scale, pow(coefficient, &self.p)?, v])
                },
            )?;
        }
        if !self.p.is_integer() {
            let positive = ctx.construct_builtin(B::Greater, &[base, zero])?;
            result = ctx.guarded(result, &[positive])?;
        }
        Ok(Some(result))
    }
}

pub(super) fn try_integrate(i: &Integrator<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    match integrate(i, e) {
        Err(err) if matches!(err.kind, ErrorKind::Undefined { .. }) => Ok(None),
        r => r,
    }
}
