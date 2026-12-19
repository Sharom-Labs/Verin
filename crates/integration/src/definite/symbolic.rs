//! Apply the fundamental theorem on certified continuous pieces. Each
//! improper endpoint is treated independently; no principal values.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, StandardDomain, SymbolOptions, Value,
};
use verin_rewriting::{binder, free_symbols, is_complete};

use super::continuity::{at, body, continuous, split_points, with_conditions};
use super::path::{Path, infinity, proved};

pub(super) fn integrate(
    ctx: &Ctx<'_>,
    integrand: Expr,
    variable: Expr,
    domain: Option<Expr>,
    mut path: Path,
    problem: Expr,
    method: &str,
) -> Result<Option<Expr>, Error> {
    if !path.real(ctx)? || !path.interior_in(ctx, domain)? {
        return Ok(None);
    }
    let ia = infinity(ctx, path.a)?;
    let ib = infinity(ctx, path.b)?;
    if path.a == path.b {
        return if ia == 0 {
            ctx.integer(Integer::ZERO).map(Some)
        } else {
            Ok(None)
        };
    }
    let reverse = ia > ib || (ia == ib && ia == 0 && proved(ctx, B::Greater, path.a, path.b)?);
    let oriented = path;
    if reverse {
        if path.set {
            return ctx.integer(Integer::ZERO).map(Some);
        }
        std::mem::swap(&mut path.a, &mut path.b);
    }
    let input = binder::abstract_body(ctx, integrand, &[variable])?;
    // A real path supplies a real coordinate even when the caller's
    // symbol had no declared domain. The endpoints remain outside it.
    let (integrand, variable) = if ctx
        .facts(variable)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
    {
        (integrand, variable)
    } else if let Some(reals) = ctx.registry().function("Reals") {
        let coordinate = ctx.fresh_symbol(
            0,
            SymbolOptions {
                domain: Some(ctx.construct(reals, &[])?),
                ..Default::default()
            },
        )?;
        (at(ctx, input, coordinate)?, coordinate)
    } else {
        return Ok(None);
    };
    if path.set && ia == 0 && ib == 0 && !proved(ctx, B::LessOrEqual, path.a, path.b)? {
        // A set interval, unlike an oriented pair, is empty if reversed.
        return Ok(None);
    }
    let Value::Expr(primitive) = crate::operation::integrate_at_depth(
        ctx,
        &[
            Value::Expr(integrand),
            Value::Expr(variable),
            Value::Text(method.into()),
        ],
        crate::rubi::SEARCH_DEPTH,
    )?
    else {
        return Err(crate::internal("expected an antiderivative"));
    };
    let f = body(ctx, input)?;
    if ia == 0 && ib == 0 {
        let check = Proper {
            ctx,
            integrand: f,
            variable,
            path: oriented,
            problem,
        };
        if let Some(result) = check.evaluate(primitive, &[], 0)? {
            return Ok(Some(result));
        }
        if continuous(ctx, f, path, false)? {
            let retained = partial_sum(ctx, variable, path, primitive)?;
            if let Some(result) = retained {
                return signed(ctx, result, reverse).map(Some);
            }
        }
    }
    if !is_complete(ctx, primitive)? {
        return Ok(None);
    }
    let primitive_lambda = binder::abstract_body(ctx, primitive, &[variable])?;
    let g = body(ctx, primitive_lambda)?;
    // One-sided evaluation requires the ordering, not just that endpoints
    // are real. Unknown order must not pick a side of a singularity.
    if infinity(ctx, path.a)? >= 0
        && infinity(ctx, path.b)? <= 0
        && !proved(ctx, B::Less, path.a, path.b)?
    {
        return Ok(None);
    }
    let mut points = split_points(ctx, input, path)?;
    for point in split_points(ctx, primitive_lambda, path)? {
        if !points.contains(&point) {
            points.push(point);
        }
    }
    let mut sorted = Vec::new();
    for point in points {
        let mut pos = sorted.len();
        while pos > 0 {
            let earlier = sorted[pos - 1];
            if proved(ctx, B::LessOrEqual, earlier, point)? {
                break;
            }
            if !proved(ctx, B::Less, point, earlier)? {
                return Ok(None);
            }
            pos -= 1;
        }
        sorted.insert(pos, point);
    }
    let endpoints = std::iter::once(path.a)
        .chain(sorted)
        .chain([path.b])
        .collect::<Vec<_>>();
    let mut pieces = Vec::new();
    let mut undecided = false;
    for pair in endpoints.windows(2) {
        let piece = Path {
            a: pair[0],
            b: pair[1],
            set: false,
        };
        if !continuous(ctx, f, piece, true)? || !continuous(ctx, g, piece, true)? {
            undecided = true;
            continue;
        }
        let lo = endpoint(
            ctx,
            primitive,
            primitive_lambda,
            variable,
            piece.a,
            "right",
            g,
        )?;
        if let End::Divergent(value) = lo {
            return divergence(ctx, problem, piece.a, "right", value).map(Some);
        }
        let hi = endpoint(
            ctx,
            primitive,
            primitive_lambda,
            variable,
            piece.b,
            "left",
            g,
        )?;
        if let End::Divergent(value) = hi {
            return divergence(ctx, problem, piece.b, "left", value).map(Some);
        }
        if let (End::Finite(lo), End::Finite(hi)) = (lo, hi) {
            pieces.push(difference(ctx, hi, lo)?);
        } else {
            undecided = true;
        }
    }
    if undecided {
        return Ok(None);
    }
    signed(ctx, ctx.construct_builtin(B::Add, &pieces)?, reverse).map(Some)
}

// Only distribute through scalar arithmetic. A split inside an opaque
// function, a binder, or a guarded condition is not a top-level case.
fn parameter_split(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Option<Expr>, Error> {
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Piecewise.id() => {
            for &[_, condition] in arguments.as_chunks::<2>().0 {
                if free_symbols(ctx, condition)?.contains(&variable) {
                    return Ok(None);
                }
            }
            Ok(Some(e))
        }
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            for &item in arguments {
                if let Some(split) = parameter_split(ctx, item, variable)? {
                    return Ok(Some(split));
                }
            }
            Ok(None)
        }
        NodeView::Guarded { value, .. } => parameter_split(ctx, value, variable),
        _ => Ok(None),
    }
}

struct Proper<'a, 'w> {
    ctx: &'a Ctx<'w>,
    integrand: Expr,
    variable: Expr,
    path: Path,
    problem: Expr,
}

impl Proper<'_, '_> {
    /// Transport parameter-only piecewise branches from the primitive to
    /// the definite result, without switching branches as x traverses the path.
    fn evaluate(
        &self,
        primitive: Expr,
        conditions: &[Expr],
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let Self {
            ctx,
            variable,
            path,
            ..
        } = *self;
        // Bound the depth of the cross-product of separate case splits.
        if depth > 4 {
            return Ok(None);
        }
        if let Some(split) = parameter_split(ctx, primitive, variable)?
            && let NodeView::Call { arguments, .. } = ctx.view(split)?
        {
            let mut known = conditions.to_vec();
            let mut branches = Vec::with_capacity(arguments.len());
            let mut solved = false;
            for &[value, condition] in arguments.as_chunks::<2>().0 {
                let branch = verin_rewriting::substitute_exact(ctx, primitive, &[(split, value)])?;
                known.push(condition);
                let answer = self.evaluate(branch, &known, depth + 1)?;
                solved |= answer.is_some();
                branches.extend([answer.unwrap_or(self.problem), condition]);
                known.pop();
                known.push(ctx.construct_builtin(B::Not, &[condition])?);
            }
            return if solved {
                ctx.construct_builtin(B::Piecewise, &branches).map(Some)
            } else {
                Ok(None)
            };
        }
        if !is_complete(ctx, primitive)? {
            return Ok(None);
        }
        let lambda = binder::abstract_body(ctx, primitive, &[variable])?;
        let g = body(ctx, lambda)?;
        if !with_conditions(ctx, self.integrand, path, false, conditions)?
            || !with_conditions(ctx, g, path, false, conditions)?
        {
            return Ok(None);
        }
        // Both have been checked throughout this closed path, within the
        // parameter case. The primitive's guards need not be reasserted at
        // the endpoints.
        let lambda = if let NodeView::Guarded { value, .. } = ctx.view(g)? {
            ctx.lambda(1, value)?
        } else {
            lambda
        };
        difference(ctx, at(ctx, lambda, path.b)?, at(ctx, lambda, path.a)?).map(Some)
    }
}

/// Preserve a finite partial answer only when the original sum and the
/// retained terms are continuous. Never use linearity to conclude that an
/// improper sum diverges just because one of its summands does.
fn partial_sum(
    ctx: &Ctx<'_>,
    variable: Expr,
    path: Path,
    primitive: Expr,
) -> Result<Option<Expr>, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(primitive)?
    else {
        return Ok(None);
    };
    if function != B::Add.id() {
        return Ok(None);
    }
    let mut known = Vec::new();
    let mut residual = Vec::new();
    for &term in arguments {
        if let NodeView::Call {
            function,
            arguments: [part, coordinate],
        } = ctx.view(term)?
            && ctx.registry().function(crate::INTEGRAL) == Some(function)
            && *coordinate == variable
        {
            residual.push(*part);
            continue;
        }
        let lambda = binder::abstract_body(ctx, term, &[variable])?;
        if !is_complete(ctx, term)? || !continuous(ctx, body(ctx, lambda)?, path, false)? {
            return Ok(None);
        }
        known.push(difference(
            ctx,
            at(ctx, lambda, path.b)?,
            at(ctx, lambda, path.a)?,
        )?);
    }
    if residual.is_empty() || known.is_empty() {
        return Ok(None);
    }
    let remaining = ctx.construct_builtin(B::Add, &residual)?;
    // Continuity of the residual is checked as well; if a method rewrote
    // the primitive into guarded terms, don't partition those terms.
    if !continuous(
        ctx,
        body(ctx, binder::abstract_body(ctx, remaining, &[variable])?)?,
        path,
        false,
    )? {
        return Ok(None);
    }
    let over = ctx.construct_builtin(B::Tuple, &[path.a, path.b])?;
    known.push(super::named_node(ctx, remaining, variable, over)?);
    ctx.construct_builtin(B::Add, &known).map(Some)
}

fn difference(ctx: &Ctx<'_>, hi: Expr, lo: Expr) -> Result<Expr, Error> {
    ctx.add(hi, signed(ctx, lo, true)?)
}

fn signed(ctx: &Ctx<'_>, value: Expr, negate: bool) -> Result<Expr, Error> {
    if negate {
        ctx.multiply(ctx.integer(Integer::from_i64(-1))?, value)
    } else {
        Ok(value)
    }
}

enum End {
    Finite(Expr),
    Divergent(Expr),
    Unknown,
}

fn endpoint(
    ctx: &Ctx<'_>,
    primitive: Expr,
    lambda: Expr,
    var: Expr,
    point: Expr,
    side: &str,
    g: Expr,
) -> Result<End, Error> {
    let infinite = infinity(ctx, point)? != 0;
    let singleton = Path {
        a: point,
        b: point,
        set: false,
    };
    if !infinite && continuous(ctx, g, singleton, false)? {
        return at(ctx, lambda, point).map(End::Finite);
    }
    let Some(op) = ctx.operation("limit") else {
        return Ok(End::Unknown);
    };
    let side = if infinite { "both" } else { side };
    let Value::Expr(value) = ctx.call(
        op,
        &[
            Value::Expr(primitive),
            Value::Expr(var),
            Value::Expr(point),
            Value::Text(side.into()),
        ],
    )?
    else {
        return Ok(End::Unknown);
    };
    if infinity(ctx, value)? != 0
        || matches!(ctx.view(value)?, NodeView::Call { function, .. } if ctx.registry().function("no_limit") == Some(function) || function == B::ComplexInfinity.id())
    {
        return Ok(End::Divergent(value));
    }
    if is_complete(ctx, value)? && ctx.facts(value)?.is_finite_scalar() {
        Ok(End::Finite(value))
    } else {
        Ok(End::Unknown)
    }
}

pub(super) fn divergence(
    ctx: &Ctx<'_>,
    problem: Expr,
    point: Expr,
    side: &str,
    value: Expr,
) -> Result<Expr, Error> {
    let head = |name| {
        ctx.registry()
            .function(name)
            .ok_or_else(|| crate::internal("missing improper integral evidence head"))
    };
    let side = ctx.integer(Integer::from_i64(if infinity(ctx, point)? != 0 {
        0
    } else if side == "left" {
        -1
    } else {
        1
    }))?;
    let proof = ctx.construct(head("improper_endpoint")?, &[point, side, value])?;
    ctx.construct(head("no_limit")?, &[problem, proof])
}
