//! Real integration paths. Endpoint pairs are oriented; set intervals are
//! not. Domain declarations are checked on the open interior of a path.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational, StandardDomain, Truth, Value,
};

#[derive(Clone, Copy)]
pub(super) struct Path {
    pub a: Expr,
    pub b: Expr,
    pub set: bool,
}

impl Path {
    pub(super) fn read(ctx: &Ctx<'_>, over: Expr) -> Result<Option<Self>, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(over)?
        else {
            return Ok(None);
        };
        Ok(match arguments {
            [a, b] if function == B::Tuple.id() => Some(Self {
                a: *a,
                b: *b,
                set: false,
            }),
            [a, b, _, _] if ctx.registry().function("Interval") == Some(function) => Some(Self {
                a: *a,
                b: *b,
                set: true,
            }),
            _ => None,
        })
    }

    pub(super) fn real(self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for e in [self.a, self.b] {
            if infinity(ctx, e)? == 0
                && !ctx
                    .facts(e)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn interior_in(self, ctx: &Ctx<'_>, domain: Option<Expr>) -> Result<bool, Error> {
        let Some(domain) = domain else {
            return Ok(true);
        };
        let NodeView::Call {
            function,
            arguments: [],
        } = ctx.view(domain)?
        else {
            return Ok(false);
        };
        let name = ctx
            .registry()
            .function_descriptor(function)
            .expect("registered domain")
            .name
            .as_str();
        let zero = ctx.integer(verin_kernel::Integer::ZERO)?;
        Ok(match name {
            "Reals" | "Complexes" | "ExtendedReals" | "ExtendedComplexes" => true,
            "PositiveReals" | "NonnegativeReals" => all_sign(ctx, self, zero, B::GreaterOrEqual)?,
            "NegativeReals" | "NonpositiveReals" => all_sign(ctx, self, zero, B::LessOrEqual)?,
            _ => false,
        })
    }
}

fn all_sign(ctx: &Ctx<'_>, path: Path, zero: Expr, relation: B) -> Result<bool, Error> {
    Ok(proved(ctx, relation, path.a, zero)? && proved(ctx, relation, path.b, zero)?)
}

pub(super) fn rational(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Rational::from_integer(n.clone())),
        NodeView::Rational(q) => Some(q.clone()),
        _ => None,
    })
}

pub(super) fn infinity(ctx: &Ctx<'_>, e: Expr) -> Result<i32, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call { function, .. } if function == B::Infinity.id() => 1,
        NodeView::Call { function, .. } if function == B::NegativeInfinity.id() => -1,
        _ => 0,
    })
}

pub(super) fn proved(ctx: &Ctx<'_>, relation: B, a: Expr, b: Expr) -> Result<bool, Error> {
    let c = ctx.construct_builtin(relation, &[a, b])?;
    if let NodeView::Call { function, .. } = ctx.view(c)? {
        if function == B::True.id() {
            return Ok(true);
        }
        if function == B::False.id() {
            return Ok(false);
        }
    }
    Ok(if let Some(op) = ctx.operation("always") {
        ctx.call(op, &[Value::Expr(c)])? == Value::Truth(Truth::True)
    } else {
        false
    })
}
