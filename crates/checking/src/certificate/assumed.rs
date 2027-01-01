//! Assumed facts as conditions: a step made inside an `.assume` rebuild
//! holds only where the facts the rebuild assumed hold.

use verin_arithmetic::Integer;
use verin_kernel::{
    BuiltinFunction, ConstructionStep, Ctx, Error, Expr, FactBits, Facts, IdSet, NodeView,
    StandardDomain,
};

use crate::recording::add_subterms;

/// The step's own conditions followed by its assumed facts, as conditions.
/// A rule sees the facts of its arguments' parts, and of what it builds
/// from them (the sum `a + b` when it merges `x^a x^b`). So a fact is kept
/// when its expression is part of an argument or has no symbol that the
/// arguments lack; facts about anything else cannot have reached the rule.
pub(crate) fn step_conditions(ctx: &Ctx<'_>, step: &ConstructionStep) -> Result<Vec<Expr>, Error> {
    let mut conditions = step.conditions.clone();
    if step.assumed.is_empty() {
        return Ok(conditions);
    }
    let mut inside = IdSet::default();
    for &argument in &step.arguments {
        add_subterms(ctx, argument, &mut inside)?;
    }
    for (e, facts) in &step.assumed {
        if inside.contains(e) || built_from(ctx, *e, &inside)? {
            fact_conditions(ctx, *e, facts, &mut conditions)?;
        }
    }
    Ok(conditions)
}

/// Whether `e` has symbols, all of them in `inside`.
fn built_from(ctx: &Ctx<'_>, e: Expr, inside: &IdSet<Expr>) -> Result<bool, Error> {
    let mut parts = IdSet::default();
    add_subterms(ctx, e, &mut parts)?;
    let mut any = false;
    for part in parts {
        if matches!(ctx.view(part)?, NodeView::Symbol(_)) {
            if !inside.contains(&part) {
                return Ok(false);
            }
            any = true;
        }
    }
    Ok(any)
}

/// `e ∈ <set>` for its number set, then one comparison with zero per sign
/// fact. Being finite is stated only where `e` is not finite anyway.
fn fact_conditions(
    ctx: &Ctx<'_>,
    e: Expr,
    facts: &Facts,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let standard = facts.domain.standard;
    let stored = ctx.stored_facts(e)?.domain.standard;
    let set = [
        (StandardDomain::NATURALS, "Naturals"),
        (StandardDomain::INTEGERS, "Integers"),
        (StandardDomain::RATIONALS, "Rationals"),
        (StandardDomain::REALS, "Reals"),
        (StandardDomain::COMPLEXES, "Complexes"),
    ]
    .into_iter()
    .find(|(flag, _)| standard.contains(*flag))
    .filter(|(flag, _)| *flag != StandardDomain::COMPLEXES || !stored.contains(*flag))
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
