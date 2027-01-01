//! Closed terms are derived only from recognized complete germs, never
//! inferred by extrapolating a finite list of coefficients.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational, SymbolOptions, Truth,
};

use verin_discrete::SeriesTail;
use verin_rewriting::binder;

use super::point::{Place, Point, Side};

/// An elementary, rational-affine coordinate `intercept + slope*x`.
/// Deliberately declines parameters, other functions and nonlinear products.
fn affine(ctx: &Ctx<'_>, e: Expr, x: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    let zero = || Rational::from_integer(Integer::ZERO);
    let one = || Rational::from_integer(Integer::ONE);
    if e == x {
        return Ok(Some((zero(), one())));
    }
    let run = ctx.run();
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some((Rational::from_integer(n.clone()), zero())),
        NodeView::Rational(q) => Some((q.clone(), zero())),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let (mut a, mut b) = (if add { zero() } else { one() }, zero());
            for &argument in arguments {
                let Some((c, d)) = affine(ctx, argument, x)? else {
                    return Ok(None);
                };
                if add {
                    (a, b) = (a.add(&c, run)?, b.add(&d, run)?);
                } else if b.is_zero() || d.is_zero() {
                    (a, b) = (
                        a.multiply(&c, run)?,
                        a.multiply(&d, run)?.add(&b.multiply(&c, run)?, run)?,
                    );
                } else {
                    return Ok(None);
                }
            }
            Some((a, b))
        }
        _ => None,
    })
}

pub(super) fn formula(ctx: &Ctx<'_>, source: Expr, place: Place) -> Result<Option<Expr>, Error> {
    let Point::Finite(at) = place.point else {
        return Ok(None);
    };
    let Some((at, _)) = affine(ctx, at, place.variable)?.filter(|(_, b)| b.is_zero()) else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(source)?
    else {
        return Ok(None);
    };
    let (argument, reciprocal) = match arguments {
        [argument]
            if [B::Exp.id(), B::Sin.id(), B::Cos.id(), B::Log.id()].contains(&function)
                || ["sinh", "cosh"]
                    .iter()
                    .any(|name| ctx.registry().function(name) == Some(function)) =>
        {
            (*argument, false)
        }
        [argument, exponent]
            if function == B::Power.id()
                && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64() == Some(-1)) =>
        {
            (*argument, true)
        }
        _ => return Ok(None),
    };
    let Some((a, b)) = affine(ctx, argument, place.variable)? else {
        return Ok(None);
    };
    let run = ctx.run();
    let center = a.add(&b.multiply(&at, run)?, run)?;
    let slope = if place.side == Side::Left {
        b.negate()
    } else {
        b
    };
    if (reciprocal && center.is_zero()) || slope.is_zero() {
        return Ok(None);
    }
    let Some(naturals) = ctx.registry().function("Naturals") else {
        return Ok(None);
    };
    let n = ctx.fresh_symbol(
        0,
        SymbolOptions {
            domain: Some(ctx.construct(naturals, &[])?),
            ..Default::default()
        },
    )?;
    let one = ctx.integer(Integer::ONE)?;
    let negative_one = ctx.integer(Integer::from_i64(-1))?;
    let t = place.basis(ctx)?;
    if reciprocal {
        // 1/(c + d·t) = Σ ((-d/c)·t)^n / c, for |d·t/c| < 1.
        let ratio = ctx.rational(slope.negate().divide(&center, run)?)?;
        let c = ctx.rational(center)?;
        return Ok(Some(ctx.multiply(
            ctx.power(ctx.multiply(ratio, t)?, n)?,
            ctx.power(c, negative_one)?,
        )?));
    }
    let z = ctx.multiply(ctx.rational(slope)?, t)?;
    if function == B::Log.id() {
        if center != Rational::ONE {
            return Ok(None);
        }
        let z = ctx.multiply(negative_one, z)?;
        let index = ctx.add(n, one)?;
        return Ok(Some(
            ctx.multiply(negative_one, Maclaurin::Log.terms(ctx, z, index)?)?,
        ));
    }
    if center.is_zero() || function == B::Exp.id() {
        let kind = if function == B::Exp.id() {
            Maclaurin::Exp
        } else if function == B::Sin.id() {
            Maclaurin::Sin
        } else if function == B::Cos.id() {
            Maclaurin::Cos
        } else if ctx.registry().function("sinh") == Some(function) {
            Maclaurin::Sinh
        } else {
            Maclaurin::Cosh
        };
        let term = kind.terms(ctx, z, n)?;
        if center.is_zero() {
            return Ok(Some(term));
        }
        let factor = ctx.construct(function, &[ctx.rational(center)?])?;
        return ctx.multiply(factor, term).map(Some);
    }
    if function != B::Sin.id() && function != B::Cos.id() {
        return Ok(None);
    }
    // D^n f(u) = f(u + n·π/2) for sine and cosine.
    let Some(pi) = ctx.registry().function("pi") else {
        return Ok(None);
    };
    let half = ctx.rational(Rational::new(Integer::ONE, Integer::from_i64(2), run)?)?;
    let shift = ctx.multiply(ctx.multiply(half, ctx.construct(pi, &[])?)?, n)?;
    let multiplier = ctx.construct(function, &[ctx.add(ctx.rational(center)?, shift)?])?;
    ctx.multiply(multiplier, Maclaurin::Exp.terms(ctx, z, n)?)
        .map(Some)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Maclaurin {
    Exp,
    Sin,
    Cos,
    Sinh,
    Cosh,
    Log,
}

impl Maclaurin {
    /// Complete Maclaurin term formula, used in both directions. `Log`
    /// represents -log(1-z) and its first exponent is 1.
    fn terms(self, ctx: &Ctx<'_>, z: Expr, n: Expr) -> Result<Expr, Error> {
        let int = |n| ctx.integer(Integer::from_i64(n));
        if self == Self::Log {
            return ctx.multiply(ctx.power(z, n)?, ctx.power(n, int(-1)?)?);
        }
        let Some(factorial) = ctx.registry().function("factorial") else {
            return Err(crate::invalid(
                "series",
                "the factorial term formula needs factorial",
            ));
        };
        let power = match self {
            Self::Exp => n,
            Self::Sin | Self::Sinh => ctx.add(ctx.multiply(int(2)?, n)?, int(1)?)?,
            Self::Cos | Self::Cosh => ctx.multiply(int(2)?, n)?,
            Self::Log => unreachable!(),
        };
        let mut term = ctx.multiply(
            ctx.power(z, power)?,
            ctx.power(ctx.construct(factorial, &[power])?, int(-1)?)?,
        )?;
        if matches!(self, Self::Sin | Self::Cos) {
            term = ctx.multiply(ctx.power(int(-1)?, n)?, term)?;
        }
        Ok(term)
    }

    fn value(self, ctx: &Ctx<'_>, z: Expr) -> Result<Option<Expr>, Error> {
        let int = |n| ctx.integer(Integer::from_i64(n));
        Ok(Some(match self {
            Self::Exp => ctx.construct_builtin(B::Exp, &[z])?,
            Self::Sin => ctx.construct_builtin(B::Sin, &[z])?,
            Self::Cos => ctx.construct_builtin(B::Cos, &[z])?,
            Self::Log => ctx.multiply(
                int(-1)?,
                ctx.construct_builtin(B::Log, &[ctx.add(int(1)?, ctx.multiply(int(-1)?, z)?)?])?,
            )?,
            Self::Sinh | Self::Cosh => {
                let name = if self == Self::Sinh { "sinh" } else { "cosh" };
                let Some(head) = ctx.registry().function(name) else {
                    return Ok(None);
                };
                ctx.construct(head, &[z])?
            }
        }))
    }
}

/// Invert the complete term formulas, never compare a sampled prefix.
/// The cheap structural screen avoids asking the expander about a generic
/// unevaluated right-infinite sum.
pub(crate) fn sum_power_series(
    ctx: &Ctx<'_>,
    lambda: Expr,
    start: Expr,
) -> Result<Option<SeriesTail>, Error> {
    let NodeView::Integer(start) = ctx.view(start)? else {
        return Ok(None);
    };
    let Some(start) = start.to_i64().filter(|n| (0..=32).contains(n)) else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let parts = match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Multiply.id() => arguments,
        _ => std::slice::from_ref(&body),
    };
    // Complete formulas expose at most a base power, a coefficient
    // denominator, and an alternating sign. Don't inspect arbitrary
    // products when looking for those shapes.
    if parts.len() > 3 {
        return Ok(None);
    }
    let int = |n| ctx.integer(Integer::from_i64(n));
    let one = int(1)?;
    let n = ctx.slot(0)?;
    let mut bases = vec![one];
    let mut factorial = false;
    let mut logarithmic = false;
    let factorial_head = ctx.registry().function("factorial");
    for &part in parts {
        let NodeView::Call {
            function,
            arguments: [base, exp],
        } = ctx.view(part)?
        else {
            continue;
        };
        if function != B::Power.id() {
            continue;
        }
        if *exp == int(-1)? {
            factorial |= matches!(ctx.view(*base)?, NodeView::Call {function,..} if Some(function)==factorial_head);
            logarithmic |= *base == n || *base == ctx.add(n, one)?;
        } else if ctx.facts(*base)?.is_finite_scalar() && binder::slotless_scalar(ctx, *base)? {
            if !bases.contains(base) {
                bases.push(*base);
            }
            // Canonical powers of -1 absorb a rational inner exponent:
            // I^n is stored as (-1)^(n/2). Reconstruct this candidate and
            // still require exact equality with the entire term formula.
            if *base == int(-1)?
                && let Some((a, b)) = affine(ctx, *exp, n)?
                && a.is_zero()
                && !b.is_integer()
            {
                let z = ctx.power(*base, ctx.rational(b)?)?;
                if !bases.contains(&z) {
                    bases.push(z);
                }
            }
        }
    }
    if !factorial && !logarithmic {
        return Ok(None);
    }
    for z in bases {
        let candidates: &[Maclaurin] = if factorial {
            &[
                Maclaurin::Exp,
                Maclaurin::Sinh,
                Maclaurin::Cosh,
                Maclaurin::Sin,
                Maclaurin::Cos,
            ]
        } else {
            &[Maclaurin::Log]
        };
        for &kind in candidates {
            for shift in 0..=i64::from(kind == Maclaurin::Log) {
                let first = if kind == Maclaurin::Log { 1 } else { 0 };
                if start + shift < first {
                    continue;
                }
                let index = ctx.add(n, int(shift)?)?;
                if kind.terms(ctx, z, index)? != body {
                    continue;
                }
                let mut guards = Vec::new();
                if kind == Maclaurin::Log {
                    if z == one {
                        return ctx
                            .construct_builtin(B::Infinity, &[])
                            .map(|v| Some(SeriesTail::Value(v)));
                    }
                    let norm = ctx.construct_builtin(B::Magnitude, &[z])?;
                    let inside = ctx.construct_builtin(B::LessOrEqual, &[norm, one])?;
                    let not_one = ctx.construct_builtin(B::NotEqual, &[z, one])?;
                    // A condition that holds only where it is defined
                    // stays as a guard; one that fails there has no answer.
                    for needed in [not_one, inside] {
                        if verin_rewriting::decide_condition(ctx, needed)?
                            == verin_rewriting::Decision::WhereDefined(false)
                        {
                            return Ok(None);
                        }
                    }
                    let decide = |c| {
                        verin_rewriting::decide_condition(ctx, c)
                            .map(|decision| decision.everywhere())
                    };
                    let mut distinct = decide(not_one)?;
                    if distinct == Truth::False {
                        return ctx
                            .construct_builtin(B::Infinity, &[])
                            .map(|v| Some(SeriesTail::Value(v)));
                    }
                    let convergence = decide(inside)?;
                    if convergence == Truth::False {
                        if decide(ctx.construct_builtin(B::Less, &[one, z])?)? == Truth::True {
                            return ctx
                                .construct_builtin(B::Infinity, &[])
                                .map(|v| Some(SeriesTail::Value(v)));
                        }
                        if decide(ctx.construct_builtin(B::Less, &[z, int(-1)?])?)? == Truth::True {
                            return Ok(Some(SeriesTail::RealOscillation));
                        }
                        return Ok(None);
                    }
                    if distinct != Truth::True {
                        // The nonzero magnitude can certify a complex
                        // difference even if its real sign is unknown.
                        let difference = ctx.add(one, ctx.multiply(int(-1)?, z)?)?;
                        let magnitude = ctx.construct_builtin(B::Magnitude, &[difference])?;
                        distinct = decide(ctx.construct_builtin(B::Less, &[int(0)?, magnitude])?)?;
                    }
                    if convergence != Truth::True {
                        guards.push(inside);
                    }
                    if distinct != Truth::True {
                        guards.push(not_one);
                    }
                }
                let Some(mut value) = kind.value(ctx, z)? else {
                    continue;
                };
                let term = ctx.lambda(1, kind.terms(ctx, z, n)?)?;
                for k in first..start + shift {
                    ctx.check()?;
                    value = ctx.add(
                        value,
                        ctx.multiply(int(-1)?, binder::instantiate(ctx, term, &[int(k)?])?)?,
                    )?;
                }
                return ctx
                    .guarded(value, &guards)
                    .map(|v| Some(SeriesTail::Value(v)));
            }
        }
    }
    Ok(None)
}
