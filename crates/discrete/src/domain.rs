//! The order belongs to the domain, not to the iteration order of an
//! internal collection.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Truth};

use super::{truth, tuple};

#[derive(Clone, Copy)]
pub(super) enum Domain<'w> {
    Range(Expr, Expr),
    Right(Expr),
    Left(Expr),
    Both,
    Finite(&'w [Expr]),
    Empty,
    Point(Expr),
    Countable,
}

impl<'w> Domain<'w> {
    pub(super) fn read(ctx: &Ctx<'w>, over: Expr, arity: usize) -> Result<Self, Error> {
        if let Some(parts) = tuple(ctx, over)? {
            let &[start, end] = parts else {
                return Err(crate::invalid(
                    "over",
                    "a range takes two inclusive endpoints",
                ));
            };
            if arity != 1 {
                return Err(crate::invalid(
                    "variables",
                    "an integer range binds one index",
                ));
            }
            for endpoint in [start, end] {
                match ctx.view(endpoint)? {
                    NodeView::Rational(_) => {
                        return Err(crate::invalid("over", "range endpoints must be integers"));
                    }
                    NodeView::Call { function, .. } if function == B::ComplexInfinity.id() => {
                        return Err(crate::invalid(
                            "over",
                            "an integer range has real endpoints",
                        ));
                    }
                    _ => {}
                }
            }
            let a = infinity(ctx, start)?;
            let b = infinity(ctx, end)?;
            return Ok(match (a, b) {
                (0, 0) => Self::Range(start, end),
                (0, 1) => Self::Right(start),
                (-1, 0) => Self::Left(end),
                (-1, 1) => Self::Both,
                _ => {
                    return Err(crate::invalid(
                        "over",
                        "use -infinity as a lower endpoint and infinity as an upper endpoint",
                    ));
                }
            });
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(over)?
        else {
            return Err(crate::invalid(
                "over",
                "give a countable set or a pair of integer endpoints",
            ));
        };
        let name = &ctx
            .registry()
            .function_descriptor(function)
            .expect("registered set")
            .name;
        match (name.as_str(), arguments) {
            (verin_sets::finite::FINITE_SET, _) => Ok(Self::Finite(arguments)),
            ("Naturals", []) if arity == 1 => Ok(Self::Right(super::int(ctx, 0)?)),
            ("Integers", []) if arity == 1 => Ok(Self::Both),
            ("Naturals" | "Integers" | "Rationals", []) => Ok(Self::Countable),
            (
                "Reals" | "Complexes" | "ExtendedReals" | "ExtendedComplexes" | "PositiveReals"
                | "NonnegativeReals" | "NegativeReals" | "NonpositiveReals" | "Functions",
                _,
            ) => Err(crate::invalid(
                "over",
                "a sum or product requires a countable set",
            )),
            ("Interval", [a, b, left_open, right_open]) => {
                let lt = |x, y| {
                    ctx.construct_builtin(B::Less, &[x, y])
                        .and_then(|c| truth(ctx, c))
                };
                if lt(*a, *b)? == Truth::True {
                    return Err(crate::invalid(
                        "over",
                        "a nondegenerate real interval is uncountable",
                    ));
                }
                if lt(*b, *a)? == Truth::True {
                    return Ok(Self::Empty);
                }
                if *a == *b {
                    return Ok(
                        if truth(ctx, *left_open)? == Truth::True
                            || truth(ctx, *right_open)? == Truth::True
                        {
                            Self::Empty
                        } else {
                            Self::Point(*a)
                        },
                    );
                }
                Ok(Self::Countable) // its cardinality is not yet decided
            }
            // An image need not have the same cardinality as its source.
            (verin_sets::finite::IMAGE_SET, [_, ..]) => Ok(Self::Countable),
            (verin_sets::finite::UNION, _) => {
                for &set in arguments {
                    Self::read(ctx, set, arity)?;
                }
                Ok(Self::Countable)
            }
            _ => Err(crate::invalid(
                "over",
                "give a countable set or a pair of integer endpoints",
            )),
        }
    }
}

fn infinity(ctx: &Ctx<'_>, bound: Expr) -> Result<i8, Error> {
    Ok(match ctx.view(bound)? {
        NodeView::Call { function, .. } if function == B::Infinity.id() => 1,
        NodeView::Call { function, .. } if function == B::NegativeInfinity.id() => -1,
        _ => 0,
    })
}

pub(super) fn distinct(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<bool, Error> {
    if a == b {
        return Ok(false);
    }
    if matches!(ctx.view(a)?, NodeView::Integer(_) | NodeView::Rational(_))
        && matches!(ctx.view(b)?, NodeView::Integer(_) | NodeView::Rational(_))
    {
        return Ok(true);
    }
    if let (Some(left), Some(right)) = (tuple(ctx, a)?, tuple(ctx, b)?) {
        if left.len() != right.len() {
            return Ok(true);
        }
        for (&a, &b) in left.iter().zip(right) {
            if distinct(ctx, a, b)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    if let (
        NodeView::Call {
            function: x,
            arguments: left,
        },
        NodeView::Call {
            function: y,
            arguments: right,
        },
    ) = (ctx.view(a)?, ctx.view(b)?)
        && x == y
        && ctx.registry().function("matrix") == Some(x)
        && left.len() == right.len()
    {
        for (&a, &b) in left.iter().zip(right) {
            if distinct(ctx, a, b)? {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    Ok(truth(ctx, ctx.construct_builtin(B::NotEqual, &[a, b])?)? == Truth::True)
}
