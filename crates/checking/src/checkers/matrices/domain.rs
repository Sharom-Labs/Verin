//! Whether a result is defined where its input isn't. The other checks
//! compare values, so they skip every point without one, and random points
//! hardly ever hit a pole. This one goes to those points on purpose: for
//! each divisor and each logarithm in the input it looks for a zero in one
//! symbol, and evaluates both sides there.
//!
//! It is independent of the code that attaches conditions: it reads only
//! the input and the result, and evaluates.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, IdMap, IdSet, NodeView, SymbolId, Truth,
};

use super::super::evaluate::{Evaluation, Evaluator};
use super::super::gaussian::Gaussian;
use super::super::points::{Sampler, symbols};
use super::super::sampling::refuted;
use super::super::truth::satisfies;

/// Divisors and logarithms tried; each costs a few evaluations.
const MAXIMUM_BASES: usize = 16;
/// Boxes for the values at a candidate point, in bits.
const PRECISION: u64 = 128;

/// Calls defined exactly where all their arguments are.
const CONTAINERS: [&str; 7] = [
    "matrix",
    "symmetric_matrix",
    "Vector",
    "row_subspace",
    "column_subspace",
    "subspace",
    "row_reduction",
];

/// Refutes `result` if it has a value at a point where one of `inputs` has
/// none. Finding no such point proves nothing.
pub(super) fn check(ctx: &Ctx<'_>, inputs: &[Expr], result: Expr, what: &str) -> Result<(), Error> {
    let bases = vanishing(ctx, inputs)?;
    if bases.is_empty() {
        return Ok(());
    }
    let mut roots = inputs.to_vec();
    roots.push(result);
    let all = symbols(ctx, &roots)?;
    let seed = roots
        .iter()
        .fold(0u128, |seed, &e| seed.rotate_left(7) ^ ctx.content_hash(e));
    let mut sampler = Sampler::new(seed);
    for base in bases {
        for (id, symbol) in symbols(ctx, &[base])? {
            ctx.check()?;
            let Some(mut point) = sampler.point(ctx, &all)? else {
                continue;
            };
            if !move_to_zero(ctx, &mut point, id, symbol, base, seed)? {
                continue;
            }
            let mut evaluator = Evaluator::new(ctx, &point, Some(PRECISION), seed);
            if all_defined(&mut evaluator, inputs)? == Some(false)
                && defined(&mut evaluator, result)? == Some(true)
            {
                let claim = ctx.claim_call(BuiltinFunction::Tuple, &roots)?;
                return Err(refuted(ctx, claim, &point, &roots, what)?);
            }
        }
    }
    Ok(())
}

/// The expressions of `inputs` whose zeros may be outside their domain:
/// bases of powers that aren't known to be nonnegative, and arguments of
/// logarithms.
fn vanishing(ctx: &Ctx<'_>, inputs: &[Expr]) -> Result<Vec<Expr>, Error> {
    let mut found = Vec::new();
    let mut seen = IdSet::default();
    let mut pending = inputs.to_vec();
    while let Some(e) = pending.pop() {
        if found.len() == MAXIMUM_BASES {
            break;
        }
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                match *arguments {
                    [base, exponent]
                        if function == BuiltinFunction::Power.id()
                            && !ctx.facts(exponent)?.bits.contains(
                                FactBits::POSITIVE | FactBits::NONNEGATIVE | FactBits::ZERO,
                            ) =>
                    {
                        found.push(base);
                    }
                    [argument] if function == BuiltinFunction::Log.id() => found.push(argument),
                    _ => {}
                }
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                for &condition in conditions {
                    // The sides of `a ≠ b` meet where `a − b` vanishes.
                    if let NodeView::Call {
                        function,
                        arguments: &[left, right],
                    } = ctx.view(condition)?
                        && function == BuiltinFunction::NotEqual.id()
                    {
                        found.push(if ctx.facts(right)?.bits.contains(FactBits::ZERO) {
                            left
                        } else {
                            let minus = ctx.integer(verin_kernel::Integer::from_i64(-1))?;
                            ctx.add(left, ctx.multiply(minus, right)?)?
                        });
                    }
                }
                pending.push(value);
            }
            _ => {}
        }
    }
    found.truncate(MAXIMUM_BASES);
    Ok(found)
}

/// Gives `symbol` the value at which `base` vanishes, if `base` is affine in
/// it (or the line through two of its values happens to end at a zero) and
/// the symbol's facts allow that value.
fn move_to_zero(
    ctx: &Ctx<'_>,
    point: &mut IdMap<SymbolId, Gaussian>,
    id: SymbolId,
    symbol: Expr,
    base: Expr,
    seed: u128,
) -> Result<bool, Error> {
    let run = ctx.run();
    let mut at = |value: Gaussian| -> Result<Option<Gaussian>, Error> {
        point.insert(id, value);
        Ok(match Evaluator::new(ctx, point, None, seed).value(base)? {
            Evaluation::Value(value) => Some(value),
            _ => None,
        })
    };
    let (Some(start), Some(end)) = (at(Gaussian::ZERO)?, at(Gaussian::from_i64(1))?) else {
        return Ok(false);
    };
    let slope = end.subtract(&start, run)?;
    if slope.is_zero() {
        return Ok(false);
    }
    let zero = start.negate().divide(&slope, run)?;
    let facts = ctx.facts(symbol)?;
    if facts.domain.custom.is_some()
        || satisfies(&zero, facts.domain.standard, facts.bits) == Some(false)
    {
        return Ok(false);
    }
    Ok(at(zero)?.is_some_and(|value| value.is_zero()))
}

fn all_defined(evaluator: &mut Evaluator<'_, '_>, values: &[Expr]) -> Result<Option<bool>, Error> {
    let mut all = Some(true);
    for &value in values {
        match defined(evaluator, value)? {
            Some(true) => {}
            Some(false) => return Ok(Some(false)),
            None => all = None,
        }
    }
    Ok(all)
}

/// Whether `e` has a value at the point; `None` when that isn't decided.
fn defined(evaluator: &mut Evaluator<'_, '_>, e: Expr) -> Result<Option<bool>, Error> {
    let ctx = evaluator.ctx;
    match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            return match evaluator.all(conditions)? {
                Truth::True => defined(evaluator, value),
                Truth::False => Ok(Some(false)),
                Truth::Unknown | Truth::UnknownWith(_) => Ok(None),
            };
        }
        NodeView::Call {
            function,
            arguments,
        } => {
            let registry = ctx.registry();
            if function == BuiltinFunction::Tuple.id()
                || CONTAINERS
                    .iter()
                    .any(|name| registry.function(name) == Some(function))
            {
                return all_defined(evaluator, arguments);
            }
            use BuiltinFunction as F;
            if [F::True, F::False]
                .iter()
                .any(|constant| function == constant.id())
            {
                return Ok(Some(true));
            }
            if [F::Equal, F::NotEqual, F::And, F::Or, F::Not]
                .iter()
                .any(|connective| function == connective.id())
            {
                return all_defined(evaluator, arguments);
            }
        }
        _ => {}
    }
    Ok(match evaluator.value(e)? {
        Evaluation::Undefined => Some(false),
        value if value.is_value() => Some(true),
        _ => None,
    })
}
