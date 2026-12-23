//! Proper factorial terms with a proved finite-support extension. The
//! interior uses only nonnegative factorial arguments; reciprocal lower
//! and upper factorials certify the zeros outside the range.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational, StandardDomain, Truth,
};

use crate::{int, rational, truth};

/// c + a*n + b*k
pub(super) type Affine = [i64; 3];

pub(super) struct Term {
    pub parameter: Expr,
    pub affine: Vec<(Affine, i64)>,
    pub step_n: Rational,
    pub step_k: Rational,
    pub prefactor: super::Poly,
}

pub(super) fn affine(ctx: &Ctx<'_>, e: Expr, n: Expr) -> Result<Option<Affine>, Error> {
    ctx.check()?;
    if e == n {
        return Ok(Some([0, 1, 0]));
    }
    let result = match ctx.view(e)? {
        NodeView::Slot(0) => [0, 0, 1],
        NodeView::Integer(i) => {
            let Some(i) = i.to_i64().filter(|i| i.unsigned_abs() <= 64) else {
                return Ok(None);
            };
            [i, 0, 0]
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let mut value = [i64::from(!add), 0, 0];
            for &part in arguments {
                let Some(rhs) = affine(ctx, part, n)? else {
                    return Ok(None);
                };
                value = if add {
                    [value[0] + rhs[0], value[1] + rhs[1], value[2] + rhs[2]]
                } else if rhs[1..] == [0, 0] {
                    value.map(|x| x * rhs[0])
                } else if value[1..] == [0, 0] {
                    rhs.map(|x| x * value[0])
                } else {
                    return Ok(None);
                };
                if value.iter().any(|x| x.unsigned_abs() > 64) {
                    return Ok(None);
                }
            }
            value
        }
        _ => return Ok(None),
    };
    Ok(Some(result))
}

impl Term {
    pub(super) fn read(
        ctx: &Ctx<'_>,
        lambda: Expr,
        a: Expr,
        b: Expr,
    ) -> Result<Option<Self>, Error> {
        if a != int(ctx, 0)? {
            return Ok(None);
        }
        let symbols = verin_rewriting::free_symbols(ctx, b)?;
        let [n] = symbols[..] else { return Ok(None) };
        if !matches!(ctx.view(n)?, NodeView::Symbol(_))
            || !ctx
                .facts(n)?
                .domain
                .standard
                .contains(StandardDomain::INTEGERS)
            || truth(ctx, ctx.construct_builtin(B::LessOrEqual, &[a, n])?)? != Truth::True
        {
            return Ok(None);
        }
        let Some([offset, slope, 0]) = affine(ctx, b, n)? else {
            return Ok(None);
        };
        if offset < 0 || !(1..=4).contains(&slope) {
            return Ok(None);
        }
        let Some(factorial) = ctx.registry().function("factorial") else {
            return Ok(None);
        };
        let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
            return Ok(None);
        };
        let mut term = Self {
            parameter: n,
            affine: Vec::new(),
            step_n: Rational::ONE,
            step_k: Rational::ONE,
            prefactor: super::constant(ctx, Rational::ONE)?,
        };
        let mut stack = vec![(body, 1i64)];
        let mut fuel = 32;
        let mut weight = 0u64;
        while let Some((part, power)) = stack.pop() {
            ctx.check()?;
            if fuel == 0 || power.unsigned_abs() > 8 {
                return Ok(None);
            }
            fuel -= 1;
            if let Some((arg, exp)) = super::super::term::factorial_factor(ctx, part, factorial)? {
                let Some([c, j, k]) = affine(ctx, arg, n)? else {
                    return Ok(None);
                };
                let p = power * exp;
                // The denominator factors can only expand their support
                // as n increases. All factorials are defined on [0, b].
                if c < 0
                    || !(0..=4).contains(&j)
                    || !(-1..=1).contains(&k)
                    || k == -1 && (j < slope || c < offset)
                    || k == -1 && p > 0
                    || k == 1 && p < 0 && j != 0
                {
                    return Ok(None);
                }
                weight += p.unsigned_abs() * j.unsigned_abs().max(k.unsigned_abs());
                if weight > 16 || p.unsigned_abs() > 8 {
                    return Ok(None);
                }
                term.affine.push(([c, j, k], p));
                continue;
            }
            if power > 0
                && let Some(p) = super::read_poly(ctx, part, n, ctx.slot(0)?, &mut 90)?
            {
                if p.is_zero()
                    || super::degree(&term.prefactor, 0) + power as u32 * super::degree(&p, 0) > 3
                    || super::degree(&term.prefactor, 1) + power as u32 * super::degree(&p, 1) > 3
                {
                    return Ok(None);
                }
                for _ in 0..power {
                    term.prefactor = super::mul(ctx, &term.prefactor, &p)?;
                }
                continue;
            }
            if rational(ctx, part)?.is_some_and(|q| !q.is_zero()) {
                continue;
            }
            match ctx.view(part)? {
                NodeView::Call {
                    function,
                    arguments,
                } if function == B::Multiply.id() => {
                    if arguments.len() > fuel || stack.len() + arguments.len() > 32 {
                        return Ok(None);
                    }
                    stack.extend(arguments.iter().map(|&arg| (arg, power)));
                }
                NodeView::Call {
                    function,
                    arguments: [base, exponent],
                } if function == B::Power.id() => {
                    if let Some(q) = rational(ctx, *base)?.filter(|q| !q.is_zero()) {
                        let Some([_, j, k]) = affine(ctx, *exponent, n)? else {
                            return Ok(None);
                        };
                        term.step_n = term
                            .step_n
                            .multiply(&q.power(j * power, ctx.run())?, ctx.run())?;
                        term.step_k = term
                            .step_k
                            .multiply(&q.power(k * power, ctx.run())?, ctx.run())?;
                    } else if let NodeView::Integer(p) = ctx.view(*exponent)? {
                        let Some(p) = p
                            .to_i64()
                            .and_then(|p| p.checked_mul(power))
                            .filter(|p| *p != 0)
                        else {
                            return Ok(None);
                        };
                        stack.push((*base, p));
                    } else {
                        return Ok(None);
                    }
                }
                _ => return Ok(None),
            }
        }
        if !term.affine.iter().any(|(f, p)| *f == [0, 0, 1] && *p < 0)
            || !term
                .affine
                .iter()
                .any(|(f, p)| *f == [offset, slope, -1] && *p < 0)
        {
            return Ok(None);
        }
        Ok(Some(term))
    }
}
