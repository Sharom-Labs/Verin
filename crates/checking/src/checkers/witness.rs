//! A point at which a claim says something (R6 in
//! docs/design/checker-extraction.md). An implication holds wherever its
//! premises fail, and an equation of partial values wherever neither side
//! is defined. A proof of either is no evidence for a value unless the
//! premises and the declared domains hold together somewhere.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, NodeView, Rational, SymbolId, Truth};

use super::evaluate::{Evaluation, Evaluator};
use super::gaussian::Gaussian;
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
    let domains = declared(ctx, &symbols)?;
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
        let mut evaluator = Evaluator::new(ctx, &point, Some(PRECISION), seed);
        if !has_facts(ctx, &symbols, &point)?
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

/// Whether the declared domain of every symbol lets it have a value, as
/// conditions.
fn declared(ctx: &Ctx<'_>, symbols: &[(SymbolId, Expr)]) -> Result<Vec<Expr>, Error> {
    let mut domains = Vec::new();
    for &(id, symbol) in symbols {
        if let Some(set) = ctx.symbol_definition(id)?.domain {
            domains.push(ctx.claim_call(BuiltinFunction::Element, &[symbol, set])?);
        }
    }
    Ok(domains)
}

/// Whether the point respects what is known of the symbols.
fn has_facts(
    ctx: &Ctx<'_>,
    symbols: &[(SymbolId, Expr)],
    point: &IdMap<SymbolId, Gaussian>,
) -> Result<bool, Error> {
    for &(id, symbol) in symbols {
        let facts = ctx.facts(symbol)?;
        if !point
            .get(&id)
            .is_some_and(|value| satisfies(value, facts.domain.standard, facts.bits) != Some(false))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether the declared domain of `variable` has points on the way to a
/// limit. `side` is 1 or -1 for the numbers right or left of `center`, 0 for
/// both, and 2 or -2 for the way to `∞` or `-∞`. One number very near (or
/// very far) stands for the way.
pub(crate) fn is_approached(
    ctx: &Ctx<'_>,
    variable: Expr,
    center: &Rational,
    side: i64,
) -> Result<bool, Error> {
    let NodeView::Symbol(id) = ctx.view(variable)? else {
        return Ok(false);
    };
    let symbols = [(id, variable)];
    let domains = declared(ctx, &symbols)?;
    let (start, distance) = if side.abs() == 2 {
        (Rational::ZERO, Rational::from_i128_ratio(1 << 100, 1)?)
    } else {
        (center.clone(), Rational::from_i128_ratio(1, 1 << 100)?)
    };
    for direction in [1, -1] {
        if side * direction < 0 {
            continue;
        }
        let step = if direction > 0 {
            distance.clone()
        } else {
            distance.negate()
        };
        let mut point = IdMap::default();
        point.insert(id, Gaussian::real(start.add(&step, ctx.run())?));
        if has_facts(ctx, &symbols, &point)?
            && Evaluator::new(ctx, &point, Some(PRECISION), 0).all(&domains)? == Truth::True
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether all of `values` have a value at some sample point and at two
/// others that differ from it a little in `variable`. A derivative needs a
/// neighborhood: `x = 0`, or `x ≤ 0` with `x ≥ 0`, leaves none.
pub(crate) fn has_open_witness(
    ctx: &Ctx<'_>,
    variable: Expr,
    values: &[Expr],
) -> Result<bool, Error> {
    let NodeView::Symbol(variable_id) = ctx.view(variable)? else {
        return Ok(false);
    };
    let mut roots = values.to_vec();
    roots.push(variable);
    let symbols = symbols(ctx, &roots)?;
    let domains = declared(ctx, &symbols)?;
    let mut equalities = Vec::new();
    for &value in values {
        if let NodeView::Guarded { conditions, .. } = ctx.view(value)? {
            for &condition in conditions {
                solved(ctx, condition, &mut equalities)?;
            }
        }
    }
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let mut sampler = Sampler::new(seed);
    let near = Rational::from_i128_ratio(1, 1 << 60)?;
    let shifts = [Rational::ZERO, near.clone(), near.negate()];
    'points: for _ in 0..ATTEMPTS {
        let Some(mut point) = sampler.point(ctx, &symbols)? else {
            continue;
        };
        for &(id, value) in &equalities {
            let found = Evaluator::new(ctx, &point, None, seed).value(value)?;
            if let Evaluation::Value(found) = found
                && id != variable_id
            {
                point.insert(id, found);
            }
        }
        let Some(middle) = point.get(&variable_id).cloned() else {
            return Ok(false);
        };
        for shift in &shifts {
            let moved = middle.add(&Gaussian::real(shift.clone()), ctx.run())?;
            point.insert(variable_id, moved);
            if !has_facts(ctx, &symbols, &point)? {
                continue 'points;
            }
            let mut evaluator = Evaluator::new(ctx, &point, Some(PRECISION), seed);
            if evaluator.all(&domains)? != Truth::True {
                continue 'points;
            }
            for &value in values {
                if !evaluator.value(value)?.is_value() {
                    continue 'points;
                }
            }
        }
        return Ok(true);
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
