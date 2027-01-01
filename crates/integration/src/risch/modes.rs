//! Polynomial parts at affine exponential monomials. Diagonalizing the
//! sine/cosine pair gives exp((a ± i b)x), or exp((a ± b)x) for the
//! hyperbolic pair. Store conjugate modes in their sum/difference basis:
//! no complex coefficients or branch choices in the real answer.
use super::*;
use crate::field::RationalField;
use verin_kernel::Rational;

fn polynomial(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Vec<Rational>>, Error> {
    let ctx = b.ctx;
    let mut dep = Dependence::new(b.variable);
    if !reading::parameters(ctx, &mut dep, e)?.is_some_and(|p| p.is_empty()) {
        return Ok(None);
    }
    let k = K::new(ctx, 0);
    let f = reading::read(&k, &dep, &[], e)?;
    if f.denominator.degree() != Some(0) {
        return Ok(None);
    }
    let d = f.denominator.coefficient(&k, 0);
    let mut v = vec![];
    for c in f.numerator.coefficients() {
        let Some(r) = k.as_rational(&k.divide(c, &d)?) else {
            return Ok(None);
        };
        v.push(r);
    }
    Ok(Some(v))
}

/// Solve (D + a + j b)y = f downwards in degree, j² = sign.
/// In the hyperbolic resonant case a=±b one eigenmode is constant.
fn pair(
    k: &RationalField<'_, '_>,
    a: &Rational,
    b: &Rational,
    sign: i64,
    f: &[Rational],
) -> Result<(Vec<Rational>, Vec<Rational>), Error> {
    let s = k.integer(sign)?;
    let d = k.subtract(&k.multiply(a, a)?, &k.multiply(&s, &k.multiply(b, b)?)?)?;
    let mut u = vec![k.zero(); f.len() + 1];
    let mut v = u.clone();
    if d.is_zero() {
        // Use the idempotents (1±j)/2. On the zero eigenvalue
        // integrate the polynomial; on the other solve at rate 2a.
        let eigen = |rate: Rational| -> Result<Vec<Rational>, Error> {
            let mut y = vec![k.zero(); f.len() + 1];
            for i in (0..f.len()).rev() {
                let n = k.integer(i as i64 + 1)?;
                if rate.is_zero() {
                    y[i + 1] = k.divide(&f[i], &n)?;
                } else {
                    y[i] = k.divide(&k.subtract(&f[i], &k.multiply(&n, &y[i + 1])?)?, &rate)?;
                }
            }
            Ok(y)
        };
        let plus = eigen(k.add(a, b)?)?;
        let minus = eigen(k.subtract(a, b)?)?;
        let two = k.integer(2)?;
        for i in 0..=f.len() {
            u[i] = k.divide(&k.add(&plus[i], &minus[i])?, &two)?;
            v[i] = k.divide(&k.subtract(&plus[i], &minus[i])?, &two)?;
        }
        return Ok((u, v));
    }
    for i in (0..f.len()).rev() {
        k.check()?;
        let j = k.integer(i as i64 + 1)?;
        let r = k.subtract(&f[i], &k.multiply(&j, &u[i + 1])?)?;
        let t = k.negate(&k.multiply(&j, &v[i + 1])?)?;
        u[i] = k.divide(
            &k.subtract(&k.multiply(a, &r)?, &k.multiply(&s, &k.multiply(b, &t)?)?)?,
            &d,
        )?;
        v[i] = k.divide(&k.subtract(&k.multiply(a, &t)?, &k.multiply(b, &r)?)?, &d)?;
    }
    Ok((u, v))
}
fn at(b: &Builder<'_, '_>, v: &[Rational], x: Expr) -> Result<Expr, Error> {
    let cs = v
        .iter()
        .map(|c| b.rational(c))
        .collect::<Result<Vec<_>, _>>()?;
    b.polynomial_at(&cs, x)
}

/// P(log x) dx = d(x Q(log x)), Q + Q' = P. This is the
/// constant-coefficient specialization of limited integration.
pub(super) fn logarithm(b: &Builder<'_, '_>, e: Expr, t: Expr) -> Result<Option<Expr>, Error> {
    let lower = Builder {
        ctx: b.ctx,
        variable: t,
        parameters: vec![],
        real: false,
    };
    let Some(mut cs) = polynomial(&lower, e)? else {
        return Ok(None);
    };
    let k = RationalField { ctx: b.ctx };
    for j in (1..cs.len()).rev() {
        cs[j - 1] = k.subtract(&cs[j - 1], &k.multiply(&cs[j], &k.integer(j as i64)?)?)?;
    }
    b.multiply(&[b.variable, at(b, &cs, t)?]).map(Some)
}

pub(super) fn affine(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let mut rest = vec![];
    let mut wave = None;
    let mut exponential = None;
    let mut dep = Dependence::new(b.variable);
    for f in args(ctx, e, B::Multiply)? {
        if let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(f)?
            && dep.mentions(ctx, u)?
        {
            if function == B::Exp.id() && exponential.is_none() {
                exponential = Some((f, u));
                continue;
            }
            if let Some((sine, hyper)) = super::trig::head(ctx, function)
                && wave.is_none()
            {
                wave = Some((u, sine, hyper));
                continue;
            }
        }
        rest.push(f);
    }
    if exponential.is_none() && wave.is_none() {
        return Ok(None);
    }
    let k = &RationalField { ctx };
    let mut x = b.variable;
    let mut a = k.zero();
    let mut h = k.zero();
    let mut weight = b.integer(1)?;
    let mut scale = b.integer(1)?;
    let mut sign = -1;
    if let Some((u, _, hyper)) = wave {
        if hyper {
            sign = 1;
        }
        if let Some(v) = polynomial(b, u)?
            && v.len() == 2
        {
            h = v[1].clone();
        } else if let NodeView::Call {
            function,
            arguments: &[arg],
        } = ctx.view(u)?
            && function == B::Exp.id()
            && arg == x
            && let Some((_, p)) = exponential
            && let Some(cs) = polynomial(b, p)?
            && cs.len() == 2
            && cs[0].is_zero()
            && cs[1].is_integer()
            && let Some(n @ 1..=256) = cs[1].numerator().to_i64()
        {
            // t=exp(x), exp(nx) dx=t^(n-1)dt, with no logarithm.
            x = u;
            h = k.one();
            exponential = None;
            rest.push(ctx.power(x, b.integer(n - 1)?)?);
        } else {
            return Ok(None);
        }
    }
    if let Some((t, u)) = exponential {
        weight = t;
        if let Some(cs) = polynomial(b, u)?
            && cs.len() == 2
        {
            a = cs[1].clone();
        } else {
            return Ok(None);
        }
    }
    // A change of variable puts an expression such as `-log(x)` in place of
    // the variable. Its factor `log(x)` is then no constant, although it
    // doesn't mention that expression.
    let symbol = matches!(ctx.view(b.variable)?, NodeView::Symbol(_));
    let mut factors = vec![];
    for f in rest {
        let number = matches!(ctx.view(f)?, NodeView::Integer(_) | NodeView::Rational(_));
        if dep.mentions(ctx, f)? || !(symbol || number) {
            factors.push(f)
        } else {
            scale = b.multiply(&[scale, f])?;
        }
    }
    let lower = Builder {
        ctx,
        variable: x,
        parameters: vec![],
        real: false,
    };
    let Some(cs) = polynomial(&lower, b.multiply(&factors)?)? else {
        return Ok(None);
    };
    let (u, v) = pair(k, &a, &h, sign, &cs)?;
    let mut answer = at(b, &u, x)?;
    if let Some((arg, sine, hyper)) = wave {
        let c = b.function(if hyper { "cosh" } else { "cos" }, arg)?;
        let s = b.function(if hyper { "sinh" } else { "sin" }, arg)?;
        let other = at(b, &v, x)?;
        answer = if answer == b.integer(0)? {
            if sine {
                b.multiply(&[other, c])?
            } else {
                b.multiply(&[b.integer(sign)?, other, s])?
            }
        } else if other == b.integer(0)? {
            b.multiply(&[answer, if sine { s } else { c }])?
        } else if sine {
            b.add(&[b.multiply(&[answer, s])?, b.multiply(&[other, c])?])?
        } else {
            b.add(&[
                b.multiply(&[answer, c])?,
                b.multiply(&[b.integer(sign)?, other, s])?,
            ])?
        };
    }
    b.multiply(&[scale, weight, answer]).map(Some)
}
