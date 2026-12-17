use cedar_kernel::*;

use crate::support::*;

#[test]
fn prefixed_names_resolve_and_the_micro_sign_reads_as_mu() {
    with_ctx(|ctx| {
        let micro = cedar_units::unit(ctx, "μs")?;
        assert_eq!(cedar_units::unit(ctx, "\u{00B5}s")?, micro);
        for name in ["km", "mg", "GHz", "kJ", "MeV", "mL", "qm", "Qm", "dam"] {
            assert!(cedar_units::unit(ctx, name).is_ok(), "{name}");
        }
        // The kilogram is its own entry; the gram takes every other prefix.
        assert_ne!(unit(ctx, "kg"), unit(ctx, "g"));
        Ok(())
    });
}

#[test]
fn misspelled_names_raise_with_suggestions() {
    with_ctx(|ctx| {
        let error = cedar_units::unit(ctx, "Kg").unwrap_err();
        let ErrorKind::UnknownName { suggestions, .. } = &error.kind else {
            panic!("{error:?}");
        };
        assert!(suggestions.contains(&"kg".to_string()));
        // No prefixes on units that don't take them, and no doubled ones.
        for name in ["kmin", "kkg", "mdegree", "meter"] {
            assert!(cedar_units::unit(ctx, name).is_err(), "{name}");
        }
        Ok(())
    });
}

#[test]
fn logarithmic_units_are_not_factors() {
    with_ctx(|ctx| {
        for name in ["dB", "Np", "B"] {
            let error = cedar_units::unit(ctx, name).unwrap_err();
            assert!(error.message.contains("logarithmic"), "{name}");
        }
        Ok(())
    });
}

#[test]
fn a_unit_is_a_positive_real_constant() {
    with_ctx(|ctx| {
        let metre = unit(ctx, "m");
        let facts = ctx.facts(metre)?;
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert!(facts.domain.standard.contains(StandardDomain::REALS));
        // So the usual rules apply: sqrt(m²) is m, and 0·m is 0.
        let square = ctx.power(metre, int(ctx, 2))?;
        assert_eq!(ctx.power(square, fraction(ctx, 1, 2))?, metre);
        assert_eq!(ctx.multiply(int(ctx, 0), metre)?, int(ctx, 0));
        Ok(())
    });
}
