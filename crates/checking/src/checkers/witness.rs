//! A point at which a claim says something (R6 in
//! docs/design/checker-extraction.md). An implication holds wherever its
//! premises fail, and an equation of partial values wherever neither side
//! is defined. A proof of either is no evidence for a value unless the
//! premises and the declared domains hold together somewhere.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView, SymbolId, Truth};

use super::evaluate::{Evaluation, Evaluator};
use super::points::{Sampler, symbols};
use super::truth::satisfies;

/// Points tried. A premise can exclude most of them.
const ATTEMPTS: usize = 48;
/// The precision of boxes, in bits.
const PRECISION: u64 = 128;

/// Whether some sample point satisfies the premise and the declared domain
/// of every symbol in `premise` and `sides`, and gives one of `candidates`
/// a value (any point will do if there is none). `false` means that no such
/// point was found, and never that there is none.
pub(crate) fn has_witness(
    ctx: &Ctx<'_>,
    premise: Option<Expr>,
    sides: [Expr; 2],
    candidates: &[Expr],
) -> Result<bool, Error> {
    let mut roots = sides.to_vec();
    roots.extend(premise);
    let symbols = symbols(ctx, &roots)?;
    let mut domains = Vec::new();
    for &(id, symbol) in &symbols {
        if let Some(set) = ctx.symbol_definition(id)?.domain {
            domains.push(ctx.claim_call(BuiltinFunction::Element, &[symbol, set])?);
        }
    }
    let mut equalities = Vec::new();
    if let Some(condition) = premise {
        solved(ctx, condition, &mut equalities)?;
    }
    for side in sides {
        if let NodeView::Guarded { conditions, .. } = ctx.view(side)? {
            for &condition in conditions {
                solved(ctx, condition, &mut equalities)?;
            }
        }
    }
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let mut sampler = Sampler::new(seed);
    let attempts = if symbols.is_empty() { 1 } else { ATTEMPTS };
    for _ in 0..attempts {
        let Some(mut point) = sampler.point(ctx, &symbols)? else {
            continue;
        };
        // `x = 0` holds at no random point. The conditions are all tested
        // below, so a value put in here cannot make a false one pass.
        for &(id, value) in &equalities {
            let found = Evaluator::new(ctx, &point, None, seed).value(value)?;
            if let Evaluation::Value(found) = found {
                point.insert(id, found);
            }
        }
        let mut allowed = true;
        for &(id, symbol) in &symbols {
            let facts = ctx.facts(symbol)?;
            allowed &= point.get(&id).is_some_and(|value| {
                satisfies(value, facts.domain.standard, facts.bits) != Some(false)
            });
        }
        let mut evaluator = Evaluator::new(ctx, &point, Some(PRECISION), seed);
        if !allowed
            || evaluator.all(&domains)? != Truth::True
            || evaluator.all(premise.as_slice())? != Truth::True
        {
            continue;
        }
        if candidates.is_empty() {
            return Ok(true);
        }
        for &candidate in candidates {
            if has_value(ctx, &mut evaluator, candidate)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The equations `symbol = value` among the parts of a conjunction.
fn solved(
    ctx: &Ctx<'_>,
    condition: Expr,
    equalities: &mut Vec<(SymbolId, Expr)>,
) -> Result<(), Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    else {
        return Ok(());
    };
    if function == BuiltinFunction::And.id() {
        for &part in arguments {
            solved(ctx, part, equalities)?;
        }
    } else if function == BuiltinFunction::Equal.id()
        && let &[left, right] = arguments
    {
        if let NodeView::Symbol(id) = ctx.view(left)? {
            equalities.push((id, right));
        } else if let NodeView::Symbol(id) = ctx.view(right)? {
            equalities.push((id, left));
        }
    }
    Ok(())
}

/// A matrix has a value where all its entries do, at one and the same point.
fn has_value(ctx: &Ctx<'_>, evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments: rows,
    } = ctx.view(e)?
        && ctx.registry().function("matrix") == Some(function)
    {
        for &row in rows {
            let NodeView::Call {
                arguments: entries, ..
            } = ctx.view(row)?
            else {
                return Ok(false);
            };
            for &entry in entries {
                if !evaluator.value(entry)?.is_value() {
                    return Ok(false);
                }
            }
        }
        return Ok(true);
    }
    Ok(evaluator.value(e)?.is_value())
}
