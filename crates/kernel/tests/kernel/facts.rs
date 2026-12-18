use std::sync::Arc;

use verin_arithmetic::{Integer, Rational};
use verin_kernel::*;

use crate::support::*;

/// Node count, as a registered slot: leaves are 1, calls 1 plus their
/// arguments' counts.
fn size(ctx: &Ctx<'_>, node: NodeView<'_>) -> Result<Option<FactValue>, Error> {
    let slot = ctx.fact_slot("test.size").unwrap();
    let of = |e: &Expr| -> Result<u64, Error> {
        let facts = ctx.facts(*e)?;
        Ok(facts
            .slots
            .iter()
            .find(|(s, _)| *s == slot)
            .map_or(0, |(_, v)| v.0))
    };
    Ok(Some(FactValue(match node {
        NodeView::Call { arguments, .. } => {
            let mut total = 1;
            for argument in arguments {
                total += of(argument)?;
            }
            total
        }
        _ => 1,
    })))
}

/// Rejects every call of `forbidden`, as a units slot rejects adding a
/// length to a time.
fn reject(ctx: &Ctx<'_>, node: NodeView<'_>) -> Result<Option<FactValue>, Error> {
    match node {
        NodeView::Call { function, .. }
            if Some(function) == ctx.registry().function("forbidden") =>
        {
            Err(Error::new(ErrorKind::ShapeMismatch, "forbidden"))
        }
        _ => Ok(None),
    }
}

/// Facts rule: the result is a positive scalar.
fn positive(_: &Ctx<'_>, _: FunctionId, _: &[Expr]) -> Facts {
    Facts {
        bits: FactBits(FactBits::POSITIVE | FactBits::SCALAR),
        ..Facts::default()
    }
}

fn extended() -> Arc<Registry> {
    let mut b = builder();
    b.fact_slot(FactSlotDescriptor {
        name: "test.size".into(),
        hook: size,
    })
    .unwrap();
    b.fact_slot(FactSlotDescriptor {
        name: "test.reject".into(),
        hook: reject,
    })
    .unwrap();
    b.function(descriptor("forbidden", FunctionProperties::default(), None))
        .unwrap();
    let norm = FunctionDescriptor {
        facts: Some(positive),
        ..descriptor("norm", FunctionProperties::default(), None)
    };
    b.function(norm).unwrap();
    let hold = descriptor(
        "hold",
        FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        },
        None,
    );
    b.builtin_function(BuiltinFunction::Hold, hold).unwrap();
    Arc::new(b.finish(DECLARED).unwrap())
}

#[test]
fn integers_know_their_sign_and_number_sets() {
    with_ctx(|ctx| {
        let facts = |e| ctx.facts(e).map(|f| (f.bits, f.domain.standard));
        let (bits, standard) = facts(int(ctx, 7))?;
        assert!(bits.contains(FactBits::POSITIVE) && bits.contains(FactBits::NONZERO));
        assert!(bits.contains(FactBits::SCALAR) && !bits.contains(FactBits::NEGATIVE));
        for set in [
            StandardDomain::INTEGERS,
            StandardDomain::RATIONALS,
            StandardDomain::REALS,
            StandardDomain::COMPLEXES,
        ] {
            assert!(standard.contains(set));
        }
        let (bits, _) = facts(int(ctx, 0))?;
        assert!(bits.contains(FactBits::ZERO) && !bits.contains(FactBits::NONZERO));
        let huge = ctx.integer(Integer::from_sign_and_limbs(true, vec![0, 1]))?;
        let (bits, _) = facts(huge)?;
        assert!(bits.contains(FactBits::NEGATIVE) && bits.contains(FactBits::NONPOSITIVE));
        Ok(())
    });
}

#[test]
fn a_whole_rational_is_an_integer() {
    with_ctx(|ctx| {
        let three = ctx.rational(Rational::from_integer(Integer::from_i64(3)))?;
        assert_eq!(three, int(ctx, 3));
        Ok(())
    });
}

#[test]
fn registered_slots_are_computed_at_construction() {
    with_registry(extended(), |ctx| {
        let slot = ctx.fact_slot("test.size").unwrap();
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let sum = ctx.add(ctx.multiply(x, y)?, int(ctx, 2))?;
        // add(2, multiply(x, y)): 1 + 0 + (1 + 1 + 1). Hooks run on symbols
        // and above them, never on numbers.
        assert_eq!(ctx.facts(sum)?.slots, vec![(slot, FactValue(4))]);
        assert!(ctx.facts(sum)?.bits.contains(FactBits::HAS_SLOT_VALUE));
        assert!(ctx.facts(int(ctx, 2))?.slots.is_empty());
        Ok(())
    });
}

#[test]
fn a_slot_hook_can_reject_a_node() {
    with_registry(extended(), |ctx| {
        let forbidden = ctx.registry().function("forbidden").unwrap();
        let error = ctx.construct(forbidden, &[sym(ctx, "x")]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ShapeMismatch));
        // Nothing below carries a slot value, so the hooks don't run: work
        // that never uses a plug-in's slot never pays for it.
        let plain = ctx.construct(forbidden, &[int(ctx, 2)])?;
        assert!(ctx.facts(plain)?.slots.is_empty());
        Ok(())
    });
}

#[test]
fn facts_rules_decide_and_containment_propagates() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        let norm = ctx.construct(ctx.registry().function("norm").unwrap(), &[x])?;
        assert!(ctx.facts(norm)?.bits.contains(FactBits::POSITIVE));
        let held = ctx.construct_builtin(BuiltinFunction::Hold, &[x])?;
        assert!(ctx.facts(held)?.bits.contains(FactBits::HAS_HOLD));
        let sum = ctx.add(held, x)?;
        assert!(ctx.facts(sum)?.bits.contains(FactBits::HAS_HOLD));
        assert!(!ctx.facts(norm)?.bits.contains(FactBits::HAS_HOLD));
        Ok(())
    });
}

#[test]
fn only_a_scalar_in_a_finite_set_without_infinities_is_a_finite_scalar() {
    let finite = Facts {
        domain: DomainFact {
            standard: StandardDomain(StandardDomain::REALS | StandardDomain::EXTENDED_REALS),
            ..DomainFact::default()
        },
        bits: FactBits(FactBits::SCALAR),
        slots: Vec::new(),
    };
    assert!(finite.is_finite_scalar());
    let mut extended = finite.clone();
    extended.domain.standard = StandardDomain(StandardDomain::EXTENDED_REALS);
    assert!(!extended.is_finite_scalar());
    let mut infinite = finite.clone();
    infinite.bits.0 |= FactBits::HAS_INFINITY;
    assert!(!infinite.is_finite_scalar());
    let mut not_scalar = finite.clone();
    not_scalar.bits = FactBits(0);
    assert!(!not_scalar.is_finite_scalar());
    let mut matrix = finite;
    matrix.domain.shape = Some(Shape(Vec::new()));
    assert!(!matrix.is_finite_scalar());
}

#[test]
fn a_scalar_not_proved_finite_may_be_infinite_wherever_it_occurs() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        assert!(!ctx.may_be_infinite(x)?);
        // A positive scalar in no number set: nothing proves it finite.
        let norm = ctx.construct(ctx.registry().function("norm").unwrap(), &[x])?;
        assert!(ctx.may_be_infinite(norm)?);
        // A part with no facts is entered.
        let forbidden = ctx.registry().function("forbidden").unwrap();
        assert!(!ctx.may_be_infinite(ctx.construct(forbidden, &[int(ctx, 2)])?)?);
        let sum = ctx.add(norm, x)?;
        assert!(ctx.may_be_infinite(sum)?);
        Ok(())
    });
}
