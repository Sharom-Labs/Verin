use verin_kernel::*;

use crate::support::*;

#[test]
fn a_mass_is_nonnegative_and_a_length_is_real() {
    with_ctx(|ctx| {
        let m = quantity(ctx, "m", "mass")?;
        let x = quantity(ctx, "x", "length")?;
        assert!(ctx.facts(m)?.bits.contains(FactBits::NONNEGATIVE));
        assert!(
            ctx.facts(x)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        );
        assert!(!ctx.facts(x)?.bits.contains(FactBits::NONNEGATIVE));
        assert_eq!(
            dimension(ctx, m),
            Some(dimension_from([0, 1, 0, 0, 0, 0, 0]))
        );
        Ok(())
    });
}

#[test]
fn values_may_be_narrowed_and_integrality_is_not_claimed() {
    with_ctx(|ctx| {
        let kind = verin_units::quantity_kind(ctx, "length")?;
        let quantities = ctx.registry().function("Quantities").unwrap();
        let naturals = ctx.construct(quantities, &[kind, set(ctx, "Naturals")])?;
        let n = ctx.symbol(
            "n",
            SymbolOptions {
                domain: Some(naturals),
                ..SymbolOptions::default()
            },
        )?;
        let facts = ctx.facts(n)?;
        assert!(facts.bits.contains(FactBits::NONNEGATIVE));
        assert!(!facts.domain.standard.contains(StandardDomain::INTEGERS));
        assert_eq!(
            dimension(ctx, n),
            Some(dimension_from([1, 0, 0, 0, 0, 0, 0]))
        );
        Ok(())
    });
}

#[test]
fn one_name_keeps_one_kind() {
    with_ctx(|ctx| {
        quantity(ctx, "q", "mass")?;
        let error = quantity(ctx, "q", "length").unwrap_err();
        assert!(matches!(error.kind, ErrorKind::NameConflict { .. }));
        Ok(())
    });
}

#[test]
fn unknown_kinds_raise_with_suggestions() {
    with_ctx(|ctx| {
        let error = verin_units::quantity_kind(ctx, "masss").unwrap_err();
        let ErrorKind::UnknownName { suggestions, .. } = &error.kind else {
            panic!("{error:?}");
        };
        assert_eq!(suggestions.first().map(String::as_str), Some("mass"));
        Ok(())
    });
}

#[test]
fn a_difference_kind_is_signed_with_the_same_dimension() {
    with_ctx(|ctx| {
        let change = quantity(ctx, "dm", "mass.difference")?;
        assert!(!ctx.facts(change)?.bits.contains(FactBits::NONNEGATIVE));
        assert!(
            ctx.facts(change)?
                .domain
                .standard
                .contains(StandardDomain::REALS)
        );
        assert_eq!(
            dimension(ctx, change),
            Some(dimension_from([0, 1, 0, 0, 0, 0, 0]))
        );
        assert!(verin_units::quantity_kind(ctx, "mass.diference").is_err());
        Ok(())
    });
}
