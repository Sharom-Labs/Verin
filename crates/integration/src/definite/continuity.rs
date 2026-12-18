//! Sufficient real-path continuity checks. Never infer continuity from
//! finite samples or from the mere fact that both endpoints are defined.

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, IdSet, Integer, NodeView, Rational, Value,
};
use verin_rewriting::binder;

use super::path::{Path, infinity, proved, rational};

fn one() -> Rational {
    Rational::from_integer(Integer::ONE)
}

pub(super) fn continuous(ctx: &Ctx<'_>, e: Expr, path: Path, open: bool) -> Result<bool, Error> {
    with_conditions(ctx, e, path, open, &[])
}

pub(super) fn with_conditions(
    ctx: &Ctx<'_>,
    e: Expr,
    path: Path,
    open: bool,
    conditions: &[Expr],
) -> Result<bool, Error> {
    let mut check = Continuity {
        ctx,
        path,
        open,
        conditions,
    };
    check.value(e)
}

struct Continuity<'a, 'w> {
    ctx: &'a Ctx<'w>,
    path: Path,
    open: bool,
    conditions: &'a [Expr],
}

impl Continuity<'_, '_> {
    fn value(&mut self, e: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        ctx.check()?;
        Ok(match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Slot(0) => true,
            NodeView::Symbol(_) => ctx.facts(e)?.is_finite_scalar(),
            NodeView::Guarded { value, conditions } => {
                for &guard in conditions {
                    if !self.guard(guard)? {
                        return Ok(false);
                    }
                }
                self.value(value)?
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                for &part in arguments {
                    if !self.value(part)? {
                        return Ok(false);
                    }
                }
                match arguments {
                    _ if [B::Add, B::Multiply, B::Exp, B::Sin, B::Cos, B::Magnitude]
                        .iter()
                        .any(|b| function == b.id()) =>
                    {
                        true
                    }
                    [base, exponent] if function == B::Power.id() => {
                        match rational(ctx, *exponent)? {
                            Some(exponent) if exponent.is_integer() => {
                                exponent.signum() >= 0 || self.nonzero(*base)?
                            }
                            Some(exponent) => self.sign(*base, 1, exponent.signum() < 0)?,
                            None => self.sign(*base, 1, true)?,
                        }
                    }
                    [base] if function == B::Sqrt.id() || function == B::Log.id() => {
                        self.sign(*base, 1, function == B::Log.id())?
                    }
                    [arg] if ctx.registry().function("arctan") == Some(function) => {
                        self.real(*arg)?
                    }
                    [] => ctx.facts(e)?.is_finite_scalar(),
                    _ => false,
                }
            }
            _ => false,
        })
    }

    fn nonzero(&mut self, e: Expr) -> Result<bool, Error> {
        if self.sign(e, 1, true)? || self.sign(e, -1, true)? {
            return Ok(true);
        }
        let ctx = self.ctx;
        let zero = ctx.integer(Integer::ZERO)?;
        if self.known(B::NotEqual, e, zero)? {
            return Ok(true);
        }
        if let NodeView::Call {
            function,
            arguments: [a, b],
        } = ctx.view(e)?
            && function == B::Add.id()
        {
            for (constant, param) in [(*a, *b), (*b, *a)] {
                if let Some(q) = rational(ctx, constant)?
                    && self.known(B::NotEqual, param, ctx.rational(q.negate())?)?
                {
                    return Ok(true);
                }
            }
        }
        let Some(roots) = zeroes(ctx, e)? else {
            return Ok(false);
        };
        let (less, greater) = if self.open {
            (B::LessOrEqual, B::GreaterOrEqual)
        } else {
            (B::Less, B::Greater)
        };
        for root in roots {
            if !((proved(ctx, less, root, self.path.a)? && proved(ctx, less, root, self.path.b)?)
                || (proved(ctx, greater, root, self.path.a)?
                    && proved(ctx, greater, root, self.path.b)?))
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn sign(&mut self, e: Expr, sign: i32, strict: bool) -> Result<bool, Error> {
        let ctx = self.ctx;
        ctx.check()?;
        if let Some((constant, slope)) = affine(ctx, e)? {
            if slope.is_zero() {
                return Ok(if strict {
                    sign * constant.signum() > 0
                } else {
                    sign * constant.signum() >= 0
                });
            }
            let zero = ctx.integer(Integer::ZERO)?;
            let slope_e = ctx.rational(slope.clone())?;
            let constant_e = ctx.rational(constant)?;
            let mut strict_end = false;
            for endpoint in [self.path.a, self.path.b] {
                let at = infinity(ctx, endpoint)?;
                if at != 0 {
                    if at * sign * slope.signum() <= 0 {
                        return Ok(false);
                    }
                    strict_end = true;
                    continue;
                }
                let value = ctx.add(constant_e, ctx.multiply(slope_e, endpoint)?)?;
                let positive = proved(
                    ctx,
                    if sign > 0 { B::Greater } else { B::Less },
                    value,
                    zero,
                )?;
                if !positive
                    && ((!self.open && strict)
                        || !proved(
                            ctx,
                            if sign > 0 {
                                B::GreaterOrEqual
                            } else {
                                B::LessOrEqual
                            },
                            value,
                            zero,
                        )?)
                {
                    return Ok(false);
                }
                strict_end |= positive;
            }
            return Ok(!strict || strict_end);
        }
        let zero = ctx.integer(Integer::ZERO)?;
        let relation = match (sign, strict) {
            (1, true) => B::Greater,
            (1, false) => B::GreaterOrEqual,
            (-1, true) => B::Less,
            _ => B::LessOrEqual,
        };
        if self.known(relation, e, zero)? {
            return Ok(true);
        }
        Ok(match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => {
                let mut any_strict = false;
                for &part in arguments {
                    if self.sign(part, sign, true)? {
                        any_strict = true;
                    } else if !self.sign(part, sign, false)? {
                        return Ok(false);
                    }
                }
                !strict || any_strict
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                let mut actual = 1;
                for &part in arguments {
                    if self.sign(part, 1, true)? {
                        continue;
                    }
                    if !self.sign(part, -1, true)? {
                        return Ok(false);
                    }
                    actual = -actual;
                }
                actual == sign
            }
            NodeView::Call {
                function,
                arguments: [base, exponent],
            } if function == B::Power.id() => {
                sign > 0
                    && matches!(ctx.view(*exponent)?, NodeView::Integer(n) if n.to_i64().is_some_and(|p| p > 0 && p % 2 == 0))
                    && self.real(*base)?
                    && (!strict || self.nonzero(*base)?)
            }
            NodeView::Call {
                function,
                arguments: [base],
            } if function == B::Magnitude.id() => sign > 0 && (!strict || self.nonzero(*base)?),
            _ => false,
        })
    }

    fn real(&self, e: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        if affine(ctx, e)?.is_some() {
            return Ok(true);
        }
        Ok(ctx
            .facts(e)?
            .domain
            .standard
            .contains(verin_kernel::StandardDomain::REALS))
    }

    fn known(&self, relation: B, a: Expr, b: Expr) -> Result<bool, Error> {
        let ctx = self.ctx;
        let condition = ctx.construct_builtin(relation, &[a, b])?;
        Ok(self.conditions.contains(&condition)
            || matches!(ctx.view(condition)?, NodeView::Call { function, arguments: [] } if function == B::True.id()))
    }

    fn guard(&mut self, condition: Expr) -> Result<bool, Error> {
        if self.conditions.contains(&condition) {
            return Ok(true);
        }
        let ctx = self.ctx;
        Ok(match ctx.view(condition)? {
            NodeView::Call {
                function,
                arguments: [],
            } if function == B::True.id() => true,
            NodeView::Call {
                function,
                arguments: [a, b],
            } if rational(ctx, *b)?.is_some_and(|q| q.is_zero()) => {
                if function == B::NotEqual.id() {
                    self.nonzero(*a)?
                } else if function == B::Greater.id() {
                    self.sign(*a, 1, true)?
                } else if function == B::GreaterOrEqual.id() {
                    self.sign(*a, 1, false)?
                } else if function == B::Less.id() {
                    self.sign(*a, -1, true)?
                } else if function == B::LessOrEqual.id() {
                    self.sign(*a, -1, false)?
                } else {
                    false
                }
            }
            NodeView::Call {
                function,
                arguments: [inside],
            } if function == B::Not.id() => match ctx.view(*inside)? {
                NodeView::Call {
                    function,
                    arguments: [a, b],
                } if function == B::Equal.id()
                    && rational(ctx, *b)?.is_some_and(|q| q.is_zero()) =>
                {
                    self.nonzero(*a)?
                }
                NodeView::Call {
                    function,
                    arguments: [a, set],
                } if function == B::Element.id() => match ctx.view(*set)? {
                    NodeView::Call {
                        function,
                        arguments: [],
                    } if ctx.registry().function("NonpositiveReals") == Some(function) => {
                        self.sign(*a, 1, true)?
                    }
                    _ => false,
                },
                _ => false,
            },
            NodeView::Call {
                function,
                arguments,
            } if function == B::And.id() => {
                for &part in arguments {
                    if !self.guard(part)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }
}

fn affine(ctx: &Ctx<'_>, e: Expr) -> Result<Option<(Rational, Rational)>, Error> {
    ctx.check()?;
    if let Some(q) = rational(ctx, e)? {
        return Ok(Some((q, Rational::ZERO)));
    }
    Ok(match ctx.view(e)? {
        NodeView::Slot(0) => Some((Rational::ZERO, one())),
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let add = function == B::Add.id();
            let (mut constant, mut slope) =
                (if add { Rational::ZERO } else { one() }, Rational::ZERO);
            for &term in arguments {
                let Some((c, s)) = affine(ctx, term)? else {
                    return Ok(None);
                };
                if add {
                    constant = constant.add(&c, ctx.run())?;
                    slope = slope.add(&s, ctx.run())?;
                } else {
                    if !slope.is_zero() && !s.is_zero() {
                        return Ok(None);
                    }
                    slope = slope
                        .multiply(&c, ctx.run())?
                        .add(&constant.multiply(&s, ctx.run())?, ctx.run())?;
                    constant = constant.multiply(&c, ctx.run())?;
                }
            }
            Some((constant, slope))
        }
        _ => None,
    })
}

pub(super) fn split_points(ctx: &Ctx<'_>, lambda: Expr, path: Path) -> Result<Vec<Expr>, Error> {
    let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
        return Ok(Vec::new());
    };
    let mut stack = vec![body];
    let mut seen = IdSet::default();
    let mut roots = Vec::new();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        let base = match ctx.view(e)? {
            NodeView::Guarded { value, .. } => {
                stack.push(value);
                continue;
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                stack.extend_from_slice(arguments);
                match arguments {
                    [base, exponent]
                        if function == B::Power.id()
                            && rational(ctx, *exponent)?
                                .is_some_and(|q| q.signum() < 0 || !q.is_integer()) =>
                    {
                        *base
                    }
                    [base] if function == B::Log.id() || function == B::Sqrt.id() => *base,
                    _ => continue,
                }
            }
            _ => continue,
        };
        let base = match ctx.view(base)? {
            NodeView::Call {
                function,
                arguments: [arg],
            } if function == B::Magnitude.id() => *arg,
            _ => base,
        };
        if let Some(zeros) = zeroes(ctx, base)? {
            for root in zeros {
                if proved(ctx, B::Less, path.a, root)?
                    && proved(ctx, B::Less, root, path.b)?
                    && !roots.contains(&root)
                {
                    roots.push(root);
                }
            }
        }
    }
    Ok(roots)
}

/// All real zeros of a supported rational polynomial, not samples or
/// guesses. The quick affine path avoids root isolation for single poles.
fn zeroes(ctx: &Ctx<'_>, base: Expr) -> Result<Option<Vec<Expr>>, Error> {
    if let Some((constant, slope)) = affine(ctx, base)? {
        return if slope.is_zero() {
            Ok((!constant.is_zero()).then(Vec::new))
        } else {
            Ok(Some(vec![
                ctx.rational(constant.negate().divide(&slope, ctx.run())?)?,
            ]))
        };
    }
    let Some(order) = ctx.operation("real_roots") else {
        return Ok(None);
    };
    if !degree(ctx, base)?.is_some_and(|d| (1..=8).contains(&d)) {
        return Ok(None);
    }
    let var = ctx.fresh_symbol(1, Default::default())?;
    let expression = at(ctx, ctx.lambda(1, base)?, var)?;
    let result = ctx.call(order, &[Value::Expr(expression), Value::Expr(var)]);
    match result {
        Ok(Value::List(roots)) => roots
            .into_iter()
            .map(|value| match value {
                Value::Expr(e) => Ok(e),
                _ => Err(crate::internal("real_roots returned a non-expression")),
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Some),
        Ok(_) => Err(crate::internal("real_roots did not return a list")),
        Err(e) if matches!(e.kind, verin_kernel::ErrorKind::InvalidArgument { .. }) => Ok(None),
        Err(e) => Err(e),
    }
}

fn degree(ctx: &Ctx<'_>, e: Expr) -> Result<Option<u32>, Error> {
    let degree = match ctx.view(e)? {
        NodeView::Slot(0) => 1,
        NodeView::Integer(_) | NodeView::Rational(_) => 0,
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() || function == B::Multiply.id() => {
            let mut total: u32 = 0;
            for &term in arguments {
                let Some(d) = degree(ctx, term)? else {
                    return Ok(None);
                };
                total = if function == B::Add.id() {
                    total.max(d)
                } else {
                    total.saturating_add(d)
                };
            }
            total
        }
        NodeView::Call {
            function,
            arguments: [base, exponent],
        } if function == B::Power.id() => {
            let NodeView::Integer(n) = ctx.view(*exponent)? else {
                return Ok(None);
            };
            let Some(n) = n.to_i64().and_then(|n| u32::try_from(n).ok()) else {
                return Ok(None);
            };
            let Some(d) = degree(ctx, *base)? else {
                return Ok(None);
            };
            d.saturating_mul(n)
        }
        _ => return Ok(None),
    };
    Ok(Some(degree))
}

pub(super) fn body(ctx: &Ctx<'_>, lambda: Expr) -> Result<Expr, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Err(crate::internal("expected one integration variable"));
    };
    Ok(body)
}

pub(super) fn at(ctx: &Ctx<'_>, lambda: Expr, endpoint: Expr) -> Result<Expr, Error> {
    binder::instantiate(ctx, lambda, &[endpoint])
}
