use verin_kernel::*;

use crate::support::*;

#[test]
fn naturals_contain_zero_and_are_nonnegative_integers() {
    with_ctx(|ctx| {
        let n = member(ctx, "n", set(ctx, "Naturals"))?;
        assert!(in_set(
            ctx,
            n,
            StandardDomain::NATURALS | StandardDomain::INTEGERS
        ));
        assert!(in_set(
            ctx,
            n,
            StandardDomain::REALS | StandardDomain::COMPLEXES
        ));
        assert!(has(ctx, n, FactBits::NONNEGATIVE | FactBits::SCALAR));
        // Zero is a natural number, so n is not known to be nonzero.
        assert!(!has(ctx, n, FactBits::NONZERO));
        Ok(())
    });
}

#[test]
fn each_number_set_gives_its_memberships_only() {
    with_ctx(|ctx| {
        let cases = [
            (
                "Integers",
                StandardDomain::INTEGERS,
                StandardDomain::NATURALS,
            ),
            (
                "Rationals",
                StandardDomain::RATIONALS,
                StandardDomain::INTEGERS,
            ),
            ("Reals", StandardDomain::REALS, StandardDomain::RATIONALS),
            (
                "Complexes",
                StandardDomain::COMPLEXES,
                StandardDomain::REALS,
            ),
        ];
        for (index, (name, member_of, not_proved)) in cases.into_iter().enumerate() {
            let x = member(ctx, &format!("x{index}"), set(ctx, name))?;
            assert!(
                in_set(ctx, x, member_of | StandardDomain::EXTENDED_COMPLEXES),
                "{name}"
            );
            assert!(!in_set(ctx, x, not_proved), "{name}");
            assert!(!has(ctx, x, FactBits::NONNEGATIVE), "{name}");
        }
        Ok(())
    });
}

#[test]
fn extended_reals_may_be_infinite() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", set(ctx, "ExtendedReals"))?;
        assert!(in_set(ctx, x, StandardDomain::EXTENDED_REALS));
        assert!(!in_set(ctx, x, StandardDomain::REALS));
        assert!(!in_set(ctx, x, StandardDomain::COMPLEXES));
        // Neither signed real infinity is the single complex infinity.
        assert!(!in_set(ctx, x, StandardDomain::EXTENDED_COMPLEXES));
        // A possibly infinite value is not erased: 0*x stays.
        let zero = int(ctx, 0);
        assert_ne!(ctx.multiply(zero, x)?, zero);
        Ok(())
    });
}

#[test]
fn half_lines_give_signs() {
    with_ctx(|ctx| {
        let positive = member(ctx, "p", set(ctx, "PositiveReals"))?;
        assert!(has(ctx, positive, FactBits::POSITIVE | FactBits::NONZERO));
        assert!(in_set(ctx, positive, StandardDomain::REALS));
        let nonnegative = member(ctx, "q", set(ctx, "NonnegativeReals"))?;
        assert!(has(ctx, nonnegative, FactBits::NONNEGATIVE));
        assert!(!has(ctx, nonnegative, FactBits::NONZERO));
        let negative = member(ctx, "r", set(ctx, "NegativeReals"))?;
        assert!(has(ctx, negative, FactBits::NEGATIVE | FactBits::NONZERO));
        let nonpositive = member(ctx, "s", set(ctx, "NonpositiveReals"))?;
        assert!(has(ctx, nonpositive, FactBits::NONPOSITIVE));
        assert!(!has(ctx, nonpositive, FactBits::NEGATIVE));
        Ok(())
    });
}
