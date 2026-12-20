//! Lowering the derivation by an exact change of variable. No inverse
//! substitution (in particular no log(exp(u)) = u assumption) is used.
use super::*;
use verin_kernel::{IdSet, StandardDomain};

/// Divide out a known differential. Cancellation conditions on the
/// temporary quotient are not needed: only use it when the remaining
/// expression is in the new variable, then pull back the primitive.
fn quotient(b: &Builder<'_, '_>, a: Expr, d: Expr) -> Result<Expr, Error> {
    let v = b.divide(a, d)?;
    Ok(match b.ctx.view(v)? {
        NodeView::Guarded { value, .. } => value,
        _ => v,
    })
}

/// The independent variable in a rational pullback can itself be a
/// composite expression. No use of its algebraic independence is needed.
fn rational_in(b: &Builder<'_, '_>, t: Expr, e: Expr) -> Result<Option<Expr>, Error> {
    let real = b.real
        && b.ctx
            .facts(t)?
            .domain
            .standard
            .contains(StandardDomain::REALS);
    rational_at(b, t, e, t, real)
}

pub(super) fn rational_at(
    b: &Builder<'_, '_>,
    t: Expr,
    e: Expr,
    at: Expr,
    real: bool,
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let mut dep = Dependence::new(t);
    if !reading::parameters(ctx, &mut dep, e)?.is_some_and(|p| p.is_empty()) {
        return Ok(None);
    }
    let k = K::new(ctx, 0);
    let f = reading::read(&k, &dep, &[], e)?;
    let q = &crate::field::RationalField { ctx };
    let read = |p: &P| {
        p::map(&k, q, p, |c| {
            k.as_rational(c)
                .ok_or_else(|| crate::internal("expected rational coefficients"))
        })
    };
    let a = read(&f.numerator)?;
    let d = read(&f.denominator)?;
    if d.is_zero() || d.degree_or_zero() > 16 {
        return Ok(None);
    }
    let lower = Builder {
        ctx,
        variable: at,
        parameters: vec![],
        real,
    };
    build::antiderivative(q, &lower, &rational::integrate(q, &a, &d)?)
}

/// Collapse rationally dependent exponentials before adjoining a
/// generator. Integer powers are single-valued even for complex x.
pub(super) fn dependent(
    b: &Builder<'_, '_>,
    e: Expr,
    heads: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    if heads.len() < 2 || heads.len() > 16 {
        return Ok(None);
    }
    let ctx = b.ctx;
    let mut changes = vec![];
    let t = b.function("exp", b.variable)?;
    for &(v, u, exp) in heads {
        if !exp {
            return Ok(None);
        }
        if u == b.variable {
            continue;
        }
        if let NodeView::Call {
            function,
            arguments: &[n, x],
        } = ctx.view(u)?
            && function == B::Multiply.id()
            && x == b.variable
            && reading::integer_exponent(ctx, n)?.is_some_and(|i| i.abs() <= 32)
        {
            changes.push((v, ctx.power(t, n)?));
        } else {
            return Ok(None);
        }
    }
    let reduced = verin_rewriting::substitute_exact(ctx, e, &changes)?;
    let reduced = match ctx.view(reduced)? {
        NodeView::Guarded { value, .. } => value,
        _ => reduced,
    };
    tower::integrate(b, reduced, t, b.variable, true)
}

/// An affine argument with algebraic or symbolic slope. The generic
/// division is only made in the nonzero branch; at zero the mode
/// is constant. Never assume independence of parameters.
fn affine(b: &Builder<'_, '_>, e: Expr, t: Expr, du: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let mut dep = Dependence::new(b.variable);
    if dep.mentions(ctx, du)? {
        return Ok(None);
    }
    // Rational in exp(ax+b) over Q, with a a symbolic or algebraic
    // constant. At a=0 the entire integrand is constant.
    if let NodeView::Call { function, .. } = ctx.view(t)?
        && function == B::Exp.id()
        && e != t
        && let Some(v) = rational_in(b, t, quotient(b, e, t)?)?
    {
        return branch(b, du, b.divide(v, du)?, b.multiply(&[e, b.variable])?);
    }
    let mut factors = args(ctx, e, B::Multiply)?;
    let Some(j) = factors.iter().position(|&f| f == t) else {
        return Ok(None);
    };
    factors.remove(j);
    let mut n = 0;
    let mut scale = vec![];
    for f in factors {
        if !dep.mentions(ctx, f)? {
            scale.push(f)
        } else if f == b.variable {
            n += 1;
        } else if let NodeView::Call {
            function,
            arguments: &[x, i],
        } = ctx.view(f)?
            && x == b.variable
            && function == B::Power.id()
            && let Some(j @ 0..=128) = reading::integer_exponent(ctx, i)?
        {
            n += j;
        } else {
            return Ok(None);
        }
    }
    let NodeView::Call {
        function,
        arguments: &[u],
    } = ctx.view(t)?
    else {
        return Ok(None);
    };
    let wave = trig::head(ctx, function);
    if wave.is_none() && function != B::Exp.id() {
        return Ok(None);
    }
    let mut terms = vec![];
    let mut c = b.multiply(&scale)?;
    for j in (0..=n).rev() {
        let k = n - j + 1;
        let mut v = t;
        if let Some((sine, hyper)) = wave {
            if (k % 2 == 1) == sine && !hyper {
                c = b.multiply(&[c, b.integer(-1)?])?;
            }
            if k % 2 == 1 {
                v = b.function(
                    match (sine, hyper) {
                        (true, true) => "cosh",
                        (true, false) => "cos",
                        (false, true) => "sinh",
                        (false, false) => "sin",
                    },
                    u,
                )?;
            }
        }
        c = b.divide(c, du)?;
        let p = if j == 0 {
            b.integer(1)?
        } else {
            ctx.power(b.variable, b.integer(j)?)?
        };
        terms.push(b.multiply(&[c, v, p])?);
        if j > 0 {
            c = b.multiply(&[c, b.integer(-j)?])?;
        }
    }
    let answer = b.add(&terms)?;
    let special = b.divide(b.multiply(&[e, b.variable])?, b.integer(n + 1)?)?;
    branch(b, du, answer, special)
}
fn branch(
    b: &Builder<'_, '_>,
    du: Expr,
    answer: Expr,
    special: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let zero = b.integer(0)?;
    if matches!(ctx.view(du)?, NodeView::Integer(_) | NodeView::Rational(_)) {
        return Ok(Some(answer));
    }
    // Carry cuts on the individual branches, never on the whole split.
    let i = Integrator {
        ctx,
        variable: b.variable,
        method: crate::operation::Method::Risch,
        rubi_depth: crate::rubi::SEARCH_DEPTH,
        citations: Default::default(),
        partial_guards: None,
    };
    let answer = i.with_derivative_guards(answer)?;
    let special = i.with_derivative_guards(special)?;
    let nz = ctx.construct_builtin(B::NotEqual, &[du, zero])?;
    let otherwise = ctx.construct_builtin(B::True, &[])?;
    ctx.construct_builtin(B::Piecewise, &[answer, nz, special, otherwise])
        .map(Some)
}

/// Integrate `c * u' * exp(u)` for an exact constant `c` that need not
/// belong to the rational coefficient field (for example `1/log(2)`).
/// Remove `exp(u)` as a factor, rather than creating a zero power of a
/// composed exponential in the temporary quotient.
pub(super) fn exponential_differential(
    b: &Builder<'_, '_>,
    e: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let factors = args(ctx, e, B::Multiply)?;
    let mut dep = Dependence::new(b.variable);
    for (i, &t) in factors.iter().enumerate() {
        let NodeView::Call {
            function,
            arguments: &[u],
        } = ctx.view(t)?
        else {
            continue;
        };
        if function != B::Exp.id() || !dep.mentions(ctx, u)? {
            continue;
        }
        let Some(du) = derivative(b, u)? else {
            continue;
        };
        if du == b.integer(0)? {
            continue;
        }
        let mut rest = factors.clone();
        rest.remove(i);
        let rest = b.multiply(&rest)?;
        let divided = b.divide(rest, du)?;
        let (c, conditions) = match ctx.view(divided)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (divided, &[][..]),
        };
        if dep.mentions(ctx, c)? || !ctx.facts(c)?.is_finite_scalar() {
            continue;
        }
        // Check the product identity away from the zeros of u'. Those
        // zeros do not prevent c*exp(u) from being a primitive. Keep any
        // independent guards, which can rule out a parameter specialization.
        if quotient(b, b.multiply(&[c, du])?, rest)? != b.integer(1)? {
            continue;
        }
        let mut guards = Vec::new();
        for &condition in conditions {
            if !dep.mentions(ctx, condition)? {
                guards.push(condition);
            }
        }
        return ctx.guarded(b.multiply(&[c, t])?, &guards).map(Some);
    }
    Ok(None)
}

pub(super) fn pullback(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let mut dep = Dependence::new(b.variable);
    let mut stack = vec![e];
    let mut seen = IdSet::default();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) || !dep.mentions(ctx, t)? {
            continue;
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(t)?
        else {
            continue;
        };
        if function == B::Add.id() || function == B::Multiply.id() || function == B::Power.id() {
            stack.extend_from_slice(arguments);
            continue;
        }
        if function != B::Exp.id() && function != B::Log.id() && trig::head(ctx, function).is_none()
        {
            continue;
        }
        let u = arguments[0];
        stack.push(u);
        let Some(du) = derivative(b, u)? else {
            continue;
        };
        if du == b.integer(0)? {
            continue;
        }
        if let Some(v) = affine(b, e, t, du)? {
            return Ok(Some(v));
        }
        if u != b.variable {
            let reduced = quotient(b, e, du)?;
            // Use only a polynomial over Q in the new variable and
            // the selected mode. A residual x is not a constant here.
            let lower = Builder {
                ctx,
                variable: u,
                parameters: vec![],
                real: b.real
                    && ctx
                        .facts(u)?
                        .domain
                        .standard
                        .contains(StandardDomain::REALS),
            };
            let mut factors = args(ctx, reduced, B::Multiply)?;
            if let Some(j) = factors.iter().position(|&v| v == t) {
                factors.remove(j);
                if reading::parameters(ctx, &mut Dependence::new(u), b.multiply(&factors)?)?
                    .is_some_and(|v| v.is_empty())
                    && let Some(v) = modes::affine(&lower, reduced)?
                {
                    return Ok(Some(v));
                }
            }
            if (function == B::Log.id() || function == B::Exp.id())
                && let Some(v) = tower::integrate(&lower, reduced, t, u, function == B::Exp.id())?
            {
                return Ok(Some(v));
            }
        }
        if let Some(dt) = derivative(b, t)?
            && dt != b.integer(0)?
            && let Some(v) = rational_in(b, t, quotient(b, e, dt)?)?
        {
            return Ok(Some(v));
        }
    }
    Ok(None)
}
