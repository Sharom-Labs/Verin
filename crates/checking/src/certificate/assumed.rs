//! Assumed facts as conditions: a step made inside an `.assume` rebuild
//! holds only where the facts the rebuild assumed hold.

use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, ConstructionStep, Ctx, Error, Expr, FactBits, Facts, IdSet, NodeView,
    StandardDomain,
};

/// The step's own conditions followed by its assumed facts, as conditions.
/// Only facts about expressions inside the step's arguments are kept: no
/// others can have reached its rule.
pub(crate) fn step_conditions(ctx: &Ctx<'_>, step: &ConstructionStep) -> Result<Vec<Expr>, Error> {
    let mut conditions = step.conditions.clone();
    if step.assumed.is_empty() {
        return Ok(conditions);
    }
    let inside = subterms(ctx, &step.arguments)?;
    for (e, facts) in &step.assumed {
        if inside.contains(e) {
            fact_conditions(ctx, *e, facts, &mut conditions)?;
        }
    }
    Ok(conditions)
}

fn subterms(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<IdSet<Expr>, Error> {
    let mut found = IdSet::default();
    let mut pending = roots.to_vec();
    while let Some(e) = pending.pop() {
        if !found.insert(e) {
            continue;
        }
        if let NodeView::Call { arguments, .. } = ctx.view(e)? {
            pending.extend_from_slice(arguments);
        }
    }
    Ok(found)
}

/// `e ∈ <set>` for its number set, then one comparison with zero per sign
/// fact.
fn fact_conditions(
    ctx: &Ctx<'_>,
    e: Expr,
    facts: &Facts,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let standard = facts.domain.standard;
    let set = [
        (StandardDomain::NATURALS, "Naturals"),
        (StandardDomain::INTEGERS, "Integers"),
        (StandardDomain::RATIONALS, "Rationals"),
        (StandardDomain::REALS, "Reals"),
    ]
    .into_iter()
    .find(|(flag, _)| standard.contains(*flag))
    .and_then(|(_, name)| ctx.registry().function(name));
    if let Some(set) = set {
        let set = ctx.construct(set, &[])?;
        out.push(ctx.claim_call(BuiltinFunction::Element, &[e, set])?);
    }
    let zero = ctx.integer(Integer::ZERO)?;
    // Equality already implies both weak signs. Do not turn an assumed
    // zero into order tests on a symbol whose declared domain is complex.
    if facts.bits.contains(FactBits::ZERO) {
        out.push(ctx.claim_call(BuiltinFunction::Equal, &[e, zero])?);
        return Ok(());
    }
    for (flag, relation) in [
        (FactBits::POSITIVE, BuiltinFunction::Greater),
        (FactBits::NEGATIVE, BuiltinFunction::Less),
        (FactBits::NONZERO, BuiltinFunction::NotEqual),
        (FactBits::NONNEGATIVE, BuiltinFunction::GreaterOrEqual),
        (FactBits::NONPOSITIVE, BuiltinFunction::LessOrEqual),
    ] {
        if facts.bits.contains(flag) {
            out.push(ctx.claim_call(relation, &[e, zero])?);
        }
    }
    Ok(())
}
