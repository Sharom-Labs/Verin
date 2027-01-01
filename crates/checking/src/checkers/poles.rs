//! Sample points at poles. A claim that forgets where a side is undefined
//! is false only there, and a random point hardly meets a single value, so
//! some points are put where a divisor or the argument of a logarithm is
//! zero, or where a condition excludes a value.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, IdSet, NodeView, SymbolId};

use super::evaluate::{Evaluation, Evaluator};
use super::gaussian::Gaussian;
use super::points::admits;

/// Excluded zeros that get points, of those in a claim.
const ZEROS: usize = 4;

/// An expression, less another one, that must not be zero.
type Excluded = (Expr, Option<Expr>);

fn excluded_zeros(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<Vec<Excluded>, Error> {
    let mut found: Vec<Excluded> = Vec::new();
    let mut seen = IdSet::default();
    let mut pending = roots.to_vec();
    while let Some(e) = pending.pop() {
        if found.len() == ZEROS {
            break;
        }
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        let excluded = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                pending.extend_from_slice(arguments);
                match *arguments {
                    [base, exponent]
                        if function == BuiltinFunction::Power.id()
                            && ctx.facts(exponent)?.bits.contains(FactBits::NEGATIVE) =>
                    {
                        Some((base, None))
                    }
                    [argument] if function == BuiltinFunction::Log.id() => Some((argument, None)),
                    [left, right] if function == BuiltinFunction::NotEqual.id() => {
                        Some((left, Some(right)))
                    }
                    _ => None,
                }
            }
            NodeView::Apply { arguments, .. } => {
                pending.extend_from_slice(arguments);
                None
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
                None
            }
            // A bound variable has no value of its own.
            _ => None,
        };
        if let Some(excluded) = excluded
            && !found.contains(&excluded)
        {
            found.push(excluded);
        }
    }
    Ok(found)
}

/// Points that differ from `point` in one symbol, each at a zero that
/// `roots` exclude. Found where the zero's expression is linear in that
/// symbol, and kept only if it is exactly zero there.
pub(super) fn points_at_poles(
    ctx: &Ctx<'_>,
    roots: &[Expr],
    symbols: &[(SymbolId, Expr)],
    point: &IdMap<SymbolId, Gaussian>,
    seed: u128,
) -> Result<Vec<IdMap<SymbolId, Gaussian>>, Error> {
    let mut points = Vec::new();
    let run = ctx.run();
    for (left, right) in excluded_zeros(ctx, roots)? {
        let value = |point: &IdMap<SymbolId, Gaussian>| -> Result<Option<Gaussian>, Error> {
            let mut evaluator = Evaluator::new(ctx, point, None, seed);
            let Evaluation::Value(value) = evaluator.value(left)? else {
                return Ok(None);
            };
            Ok(match right {
                None => Some(value),
                Some(right) => match evaluator.value(right)? {
                    Evaluation::Value(other) => Some(value.subtract(&other, run)?),
                    _ => None,
                },
            })
        };
        for &(id, _) in symbols {
            if !point.contains_key(&id) {
                continue;
            }
            let mut moved = point.clone();
            moved.insert(id, Gaussian::ZERO);
            let Some(at_zero) = value(&moved)? else {
                continue;
            };
            moved.insert(id, Gaussian::ONE);
            let Some(at_one) = value(&moved)? else {
                continue;
            };
            let slope = at_zero.subtract(&at_one, run)?;
            if slope.is_zero() {
                continue;
            }
            moved.insert(id, at_zero.divide(&slope, run)?);
            if value(&moved)?.is_some_and(|value| value.is_zero()) && admits(ctx, symbols, &moved)?
            {
                points.push(moved);
                break;
            }
        }
    }
    Ok(points)
}
