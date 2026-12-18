//! Entire first-order separable equations y' = p(x)y and y' = p(x).
//! A polynomial primitive P gives (y exp(-P))' = 0 or (y-P)' = 0.
//! Neither derivation divides by y: the zero solution is never lost.
use crate::{
    build, domain,
    equations::Equations,
    invalid, polynomial, request,
    value::{self, Case},
};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, NodeView, SymbolOptions, Truth, Value};

fn derivative(ctx: &Ctx<'_>, e: Expr, f: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Apply {
        head,
        arguments: [x],
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if build::is_call(ctx, head, "derivative_of")?
        && let NodeView::Call {
            arguments: [g, i], ..
        } = ctx.view(head)?
        && *g == f
        && *i == build::integer(ctx, 1)?
        && matches!(ctx.view(*x)?, NodeView::Symbol(_))
        && *x != f
    {
        return Ok(Some(*x));
    }
    Ok(None)
}

pub(crate) fn solve(
    ctx: &Ctx<'_>,
    input: &Equations,
    vars: &[Expr],
    given: &Value,
    over: &Value,
) -> Result<Option<Vec<Case>>, Error> {
    let ([f], [eq, ..]) = (vars, input.equations.as_slice()) else {
        return Ok(None);
    };
    if input.forms.len() != 1 || !input.constraints.is_empty() || !input.guards.is_empty() {
        return Ok(None);
    }
    let domain::Domain::Other(space) = domain::of(ctx, *f)? else {
        return Ok(None);
    };
    if !build::is_call(ctx, space, "Functions")? {
        return Ok(None);
    }
    let NodeView::Call {
        arguments: [codomain, _],
        ..
    } = ctx.view(space)?
    else {
        return Ok(None);
    };
    let Some(&[a, b]) = build::builtin_arguments(ctx, *eq, F::Equal)? else {
        return Ok(None);
    };
    let (x, rhs) = if let Some(x) = derivative(ctx, a, *f)? {
        (x, b)
    } else if let Some(x) = derivative(ctx, b, *f)? {
        (x, a)
    } else {
        return Ok(None);
    };
    if !domain::all_standard(ctx, &[x])? {
        return Ok(None);
    }
    let regions = request::mapping(over, "over")?;
    let region = match regions.as_slice() {
        [] => None,
        [(v, set)] if *v == x => {
            if !build::is_call(ctx, *set, "Reals")? && !build::is_call(ctx, *set, "Interval")? {
                return Ok(None);
            }
            if build::mentions(ctx, *set, &[x, *f])? {
                return Err(invalid(
                    "over",
                    "the region must be independent of the solution",
                ));
            }
            request::check_domain(ctx, x, *set)?;
            Some(*set)
        }
        _ => {
            return Err(invalid(
                "over",
                "give the region of the independent variable",
            ));
        }
    };
    let real = build::is_call(ctx, *codomain, "Reals")?;
    if !(build::is_call(ctx, *codomain, "Complexes")?
        || real && (region.is_some() || domain::of(ctx, x)? == domain::Domain::Reals))
    {
        return Ok(None);
    }
    let y = ctx.apply(*f, &[x])?;
    let mut proportional = false;
    let mut factors = Vec::new();
    for &factor in build::builtin_arguments(ctx, rhs, F::Multiply)?.unwrap_or(&[rhs]) {
        if factor == y && !proportional {
            proportional = true
        } else {
            factors.push(factor)
        }
    }
    let coefficient = build::multiply(ctx, &factors)?;
    if build::mentions(ctx, coefficient, &[*f])? {
        return Ok(None);
    }
    let Some(mut p) = polynomial::read(ctx, coefficient, &[x])? else {
        return Ok(None);
    };
    if !p.is_rational(ctx)? {
        return Ok(None);
    }
    for (powers, c) in &mut p.terms {
        let Some(n) = powers[0].checked_add(1) else {
            return Ok(None);
        };
        powers[0] = n;
        *c = build::divide(ctx, *c, build::integer(ctx, i64::from(n))?)?;
    }
    let slot = ctx.slot(0)?;
    let mut primitive = polynomial::expression(ctx, &p, &[slot])?;
    let initial = request::mapping(given, "given")?;
    let mut constants = vec![];
    let scale = match initial.as_slice() {
        [] => {
            let c = ctx.fresh_symbol(
                0,
                SymbolOptions {
                    domain: Some(*codomain),
                    ..Default::default()
                },
            )?;
            constants.push(c);
            c
        }
        [(at, v)] => {
            let NodeView::Apply {
                head,
                arguments: [t],
            } = ctx.view(*at)?
            else {
                return Ok(None);
            };
            if head != *f
                || build::rational_value(ctx, *t)?.is_none()
                || build::rational_value(ctx, *v)?.is_none()
            {
                return Ok(None);
            }
            if let Some(set) = region {
                match build::decide(ctx, request::member(ctx, *t, set)?)? {
                    Truth::False => {
                        return Err(invalid(
                            "given",
                            "the initial point must lie in the specified region",
                        ));
                    }
                    Truth::Unknown => return Ok(None),
                    Truth::True => {}
                }
            }
            primitive = build::subtract(ctx, primitive, polynomial::expression(ctx, &p, &[*t])?)?;
            *v
        }
        _ => return Ok(None),
    };
    let mut body = if proportional {
        ctx.multiply(scale, ctx.construct_builtin(F::Exp, &[primitive])?)?
    } else {
        ctx.add(scale, primitive)?
    };
    if let Some(set) = region {
        body = ctx.guarded(body, &[request::member(ctx, slot, set)?])?;
    }
    let function = ctx.lambda(1, body)?;
    Ok(Some(value::always(
        ctx,
        value::image_set(ctx, function, &constants)?,
    )?))
}
