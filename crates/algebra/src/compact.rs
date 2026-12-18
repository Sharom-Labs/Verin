//! Structural questions about a pending expansion. Keep a reference to the
//! original DAG in a workspace-local fact slot. Never treat a missing slot
//! as evidence about a deferred value.
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, Integer, NodeView};

#[doc(hidden)]
pub fn compact(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(e)?, NodeView::Pending(_)) {
        return Ok(None);
    }
    let Some(slot) = ctx.fact_slot("expand.source") else {
        return Ok(None);
    };
    Ok(ctx
        .facts(e)?
        .slots
        .iter()
        .find(|(k, _)| *k == slot)
        .map(|(_, v)| Expr::from_bits(v.0)))
}

/// Sufficient degree calculation in the free polynomial algebra over Q.
/// If leading summands might cancel, use the general polynomial reader.
pub(super) fn degree(
    ctx: &Ctx<'_>,
    e: Expr,
    vars: &[Expr],
    memo: &mut IdMap<Expr, u64>,
) -> Result<Option<u64>, Error> {
    ctx.check()?;
    if let Some(d) = memo.get(&e) {
        return Ok(Some(*d));
    }
    let d = match ctx.view(e)? {
        NodeView::Integer(n) if !n.is_zero() => 0,
        NodeView::Rational(_) => 0,
        NodeView::Symbol(_) if ctx.facts(e)?.is_finite_scalar() => u64::from(vars.contains(&e)),
        NodeView::Call {
            function,
            arguments: [x, n],
        } if function == F::Power.id() => {
            let NodeView::Integer(n) = ctx.view(*n)? else {
                return Ok(None);
            };
            let Some(n) = n.to_i64().filter(|&n| n > 0) else {
                return Ok(None);
            };
            let Some(d) = degree(ctx, *x, vars, memo)?.and_then(|d| d.checked_mul(n as u64)) else {
                return Ok(None);
            };
            d
        }
        NodeView::Call {
            function,
            arguments,
        } if function == F::Add.id() || function == F::Multiply.id() => {
            let mut d = 0u64;
            let mut count = 0;
            for &arg in arguments {
                let Some(k) = degree(ctx, arg, vars, memo)? else {
                    return Ok(None);
                };
                if function == F::Multiply.id() {
                    let Some(n) = d.checked_add(k) else {
                        return Ok(None);
                    };
                    d = n
                } else if k > d {
                    d = k;
                    count = 1
                } else if k == d {
                    count += 1
                }
            }
            if count > 1 {
                return Ok(None);
            }
            d
        }
        _ => return Ok(None),
    };
    memo.insert(e, d);
    Ok(Some(d))
}

/// A truncated product only needs degrees through the requested power.
/// Reject non-polynomial input instead of silently taking a Taylor series.
fn multiply(
    ctx: &Ctx<'_>,
    a: &[Expr],
    b: &[Expr],
    limit: usize,
    zero: Expr,
) -> Result<Vec<Expr>, Error> {
    let mut result = vec![zero; (a.len() + b.len() - 1).min(limit)];
    for (i, &x) in a.iter().enumerate() {
        ctx.check()?;
        if x == zero {
            continue;
        }
        for (j, &y) in b.iter().take(limit - i).enumerate() {
            if y != zero {
                result[i + j] = ctx.add(result[i + j], ctx.multiply(x, y)?)?
            }
        }
    }
    Ok(result)
}
#[doc(hidden)]
pub fn polynomial_coefficient(ctx: &Ctx<'_>, input: Expr, power: Expr) -> Result<Expr, Error> {
    let bad = || {
        crate::error::invalid_arguments(
            "coefficient_of",
            "a polynomial and a nonnegative integer power of a symbol",
        )
    };
    let (p, g) = crate::operations::split_guards(ctx, input)?;
    if let Some(c) = crate::scoped::coefficient(ctx, p, power)? {
        return crate::operations::with_guards(ctx, c, &g);
    }
    let (x, k) = match ctx.view(power)? {
        NodeView::Symbol(_) => (power, 1),
        NodeView::Call {
            function,
            arguments: [x, n],
        } if function == F::Power.id() && matches!(ctx.view(*x)?, NodeView::Symbol(_)) => {
            let NodeView::Integer(n) = ctx.view(*n)? else {
                return Err(bad());
            };
            (
                *x,
                n.to_i64()
                    .filter(|&n| (1..=100000).contains(&n))
                    .ok_or_else(bad)? as usize,
            )
        }
        _ => return Err(bad()),
    };
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let mut stack = vec![(p, false)];
    let mut memo = IdMap::<Expr, Vec<Expr>>::default();
    while let Some((e, visited)) = stack.pop() {
        ctx.check()?;
        if memo.contains_key(&e) {
            continue;
        }
        let cs = match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) => vec![e],
            NodeView::Symbol(_) if ctx.facts(e)?.is_finite_scalar() => {
                if e == x {
                    vec![zero, one]
                } else {
                    vec![e]
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if [F::Multiply, F::Add, F::Power]
                .iter()
                .any(|f| f.id() == function) =>
            {
                if !visited {
                    stack.push((e, true));
                    stack.extend(arguments.iter().map(|&a| (a, false)));
                    continue;
                }
                if function == F::Power.id() {
                    let NodeView::Integer(n) = ctx.view(arguments[1])? else {
                        return Err(bad());
                    };
                    let mut n = n.to_i64().filter(|&n| n >= 0).ok_or_else(bad)?;
                    let mut a = memo[&arguments[0]].clone();
                    let mut out = vec![one];
                    while n > 0 {
                        if n & 1 == 1 {
                            out = multiply(ctx, &out, &a, k + 1, zero)?
                        }
                        n >>= 1;
                        if n != 0 {
                            a = multiply(ctx, &a, &a, k + 1, zero)?
                        }
                    }
                    out
                } else if function == F::Add.id() {
                    let mut out = vec![zero];
                    for a in arguments {
                        let b = &memo[a];
                        out.resize(out.len().max(b.len()), zero);
                        for (x, &y) in out.iter_mut().zip(b) {
                            *x = ctx.add(*x, y)?
                        }
                    }
                    out
                } else {
                    let mut out = vec![one];
                    for a in arguments {
                        out = multiply(ctx, &out, &memo[a], k + 1, zero)?
                    }
                    out
                }
            }
            _ => return Err(bad()),
        };
        memo.insert(e, cs);
    }
    crate::operations::with_guards(ctx, memo[&p].get(k).copied().unwrap_or(zero), &g)
}

/// Bound the work of a formal-zero test without first constructing all
/// expanded terms. A failure to prove zero says nothing about identity.
#[doc(hidden)]
pub fn compact_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    use crate::convert::{Generators, Mode, to_polynomial};
    let mut stack = vec![e];
    let mut cost = 0;
    while let Some(t) = stack.pop() {
        ctx.check()?;
        cost += 1;
        if cost > 64 {
            return Ok(false);
        }
        match ctx.view(t)? {
            NodeView::Symbol(_) if ctx.facts(t)?.is_finite_scalar() => {}
            NodeView::Integer(_) | NodeView::Rational(_) => {}
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() || function == F::Multiply.id() => {
                stack.extend_from_slice(arguments)
            }
            NodeView::Call {
                function,
                arguments: [base, power],
            } if function == F::Power.id() => {
                let NodeView::Integer(n) = ctx.view(*power)? else {
                    return Ok(false);
                };
                let Some(k) = n.to_i64().filter(|&n| (1..=16).contains(&n)) else {
                    return Ok(false);
                };
                stack.extend(std::iter::repeat_n(*base, k as usize));
            }
            _ => return Ok(false),
        }
    }
    let generators = Generators::of(ctx, &[e], Mode::Strict)?;
    if generators.count() > 4 {
        return Ok(false);
    }
    Ok(to_polynomial(ctx, &generators, e)?.is_zero())
}
