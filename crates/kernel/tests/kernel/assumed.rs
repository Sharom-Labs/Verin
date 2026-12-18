use std::sync::Arc;

use verin_kernel::*;

use crate::support::*;

/// Facts rule: the call has its argument's sign bits (like a toy `abs` on
/// nonnegative values would).
fn same_sign(ctx: &Ctx<'_>, _: FunctionId, arguments: &[Expr]) -> Facts {
    let bits = arguments
        .first()
        .and_then(|&argument| ctx.facts(argument).ok())
        .map_or(0, |facts| facts.bits.0);
    Facts {
        bits: FactBits(bits & (FactBits::NONNEGATIVE | FactBits::POSITIVE)),
        ..Facts::default()
    }
}

/// Construction rule: `unwrap(a)` becomes `a` when `a` is known
/// nonnegative, as `sqrt(t**2)` becomes `t`.
fn unwrap_nonnegative(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let argument = c.arguments()[0];
    if c.ctx()
        .facts(argument)?
        .bits
        .contains(FactBits::NONNEGATIVE)
    {
        return Ok(RuleOutcome::Replace(argument));
    }
    Ok(RuleOutcome::Keep)
}

fn registry() -> Arc<Registry> {
    let mut b = builder();
    let wrap = FunctionDescriptor {
        facts: Some(same_sign),
        ..descriptor("wrap", FunctionProperties::default(), None)
    };
    b.function(wrap).unwrap();
    b.function(descriptor(
        "unwrap",
        FunctionProperties::default(),
        Some(unwrap_nonnegative),
    ))
    .unwrap();
    Arc::new(b.finish(DECLARED).unwrap())
}

fn call(ctx: &Ctx<'_>, name: &str, argument: Expr) -> Result<Expr, Error> {
    ctx.construct(ctx.registry().function(name).unwrap(), &[argument])
}

fn nonnegative() -> Facts {
    Facts {
        bits: FactBits(FactBits::NONNEGATIVE),
        ..Facts::default()
    }
}

#[test]
fn assumed_facts_reach_symbols_and_the_calls_above_them() {
    with_registry(registry(), |ctx| {
        let t = sym(ctx, "t");
        let wrapped = call(ctx, "wrap", t)?;
        let bits = |ctx: &Ctx<'_>, e| ctx.facts(e).map(|f| f.bits);
        assert!(!bits(ctx, wrapped)?.contains(FactBits::NONNEGATIVE));
        ctx.with_assumed_facts(&[(t, nonnegative())], |ctx| -> Result<(), Error> {
            assert!(bits(ctx, t)?.contains(FactBits::NONNEGATIVE));
            // Stored facts are kept alongside the assumed ones.
            assert!(bits(ctx, t)?.contains(FactBits::SCALAR));
            // The facts rule runs again on the call above the assumed symbol.
            assert!(bits(ctx, wrapped)?.contains(FactBits::NONNEGATIVE));
            Ok(())
        })?;
        assert!(!bits(ctx, t)?.contains(FactBits::NONNEGATIVE));
        assert!(!bits(ctx, wrapped)?.contains(FactBits::NONNEGATIVE));
        Ok(())
    });
}

#[test]
fn rules_see_assumed_facts_but_stored_facts_never_do() {
    with_registry(registry(), |ctx| {
        let t = sym(ctx, "t");
        let wrapped = ctx.with_assumed_facts(&[(t, nonnegative())], |ctx| {
            // Built inside the scope: the rule fires on the assumed fact...
            assert_eq!(call(ctx, "unwrap", t).unwrap(), t);
            // ...but a node interned here stores unconditional facts.
            call(ctx, "wrap", t).unwrap()
        });
        assert!(!ctx.facts(wrapped)?.bits.contains(FactBits::NONNEGATIVE));
        assert_ne!(call(ctx, "unwrap", t)?, t);
        Ok(())
    });
}

#[test]
fn nested_scopes_join_their_facts() {
    with_registry(registry(), |ctx| {
        let t = sym(ctx, "t");
        let nonzero = Facts {
            bits: FactBits(FactBits::NONZERO),
            ..Facts::default()
        };
        ctx.with_assumed_facts(&[(t, nonnegative())], |ctx| {
            ctx.with_assumed_facts(&[(t, nonzero)], |ctx| {
                let bits = ctx.facts(t).unwrap().bits;
                assert!(bits.contains(FactBits::NONNEGATIVE) && bits.contains(FactBits::NONZERO));
            })
        });
        Ok(())
    });
}

#[test]
fn a_call_kept_outside_a_scope_is_rebuilt_inside_it() {
    with_registry(registry(), |ctx| {
        let t = sym(ctx, "t");
        // Kept twice outside any scope (the second time reuses the node)...
        let kept = call(ctx, "unwrap", t)?;
        assert_eq!(call(ctx, "unwrap", t)?, kept);
        assert_ne!(kept, t);
        // ...yet the rule still runs inside a scope that assumes the fact.
        let inside = ctx.with_assumed_facts(&[(t, nonnegative())], |ctx| call(ctx, "unwrap", t))?;
        assert_eq!(inside, t);
        Ok(())
    });
}
