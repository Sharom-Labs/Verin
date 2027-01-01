//! Which conditions imply which facts, and which are dropped as proved.

use verin_kernel::*;

use crate::support::*;

#[test]
fn either_orientation_of_an_order_works() {
    with_ctx(|ctx| {
        let t = symbol(ctx, "t");
        let root = root_of_square(ctx, t)?;
        let zero = int(ctx, 0);
        for condition in [
            relation(ctx, BuiltinFunction::LessOrEqual, zero, t),
            relation(ctx, BuiltinFunction::Less, zero, t),
            relation(ctx, BuiltinFunction::Greater, t, zero),
        ] {
            assert_eq!(
                parts(ctx, assume(ctx, root, condition)?),
                (t, vec![condition])
            );
        }
        // t <= 0 makes t nonpositive: sqrt(t**2) stays.
        let nonpositive = relation(ctx, BuiltinFunction::LessOrEqual, t, zero);
        assert_eq!(parts(ctx, assume(ctx, root, nonpositive)?).0, root);
        Ok(())
    });
}

#[test]
fn orders_and_equations_follow_the_other_side() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = root_of_square(ctx, x)?;
        let y = member(ctx, "y", "PositiveReals");
        for function in [BuiltinFunction::Greater, BuiltinFunction::Equal] {
            let condition = relation(ctx, function, x, y);
            assert_eq!(parts(ctx, assume(ctx, root, condition)?).0, x);
        }
        // A chain through another condition: x > z and z >= 1.
        let z = symbol(ctx, "z");
        let both = ctx.construct_builtin(
            BuiltinFunction::And,
            &[
                relation(ctx, BuiltinFunction::Greater, x, z),
                relation(ctx, BuiltinFunction::GreaterOrEqual, z, int(ctx, 1)),
            ],
        )?;
        let (value, guards) = parts(ctx, assume(ctx, root, both)?);
        assert_eq!((value, guards.len()), (x, 2));
        // Compared with a value that may be complex, nothing follows.
        let w = symbol(ctx, "w");
        let condition = relation(ctx, BuiltinFunction::Greater, x, w);
        assert_eq!(parts(ctx, assume(ctx, root, condition)?).0, root);
        Ok(())
    });
}

#[test]
fn a_nonzero_condition_removes_the_need_for_a_guard() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let nonzero = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        // x**-1 * x**2 merges to x once x is known nonzero.
        let product = ctx.multiply(ctx.power(x, int(ctx, -1))?, ctx.power(x, int(ctx, 2))?)?;
        assert_eq!(
            parts(ctx, assume(ctx, product, nonzero)?),
            (x, vec![nonzero])
        );
        Ok(())
    });
}

#[test]
fn conditions_the_domains_prove_are_dropped() {
    with_ctx(|ctx| {
        let t = member(ctx, "t", "PositiveReals");
        let n = member(ctx, "n", "Naturals");
        let zero = int(ctx, 0);
        let e = ctx.add(t, n)?;
        for condition in [
            relation(ctx, BuiltinFunction::Greater, t, zero),
            relation(ctx, BuiltinFunction::GreaterOrEqual, t, zero),
            relation(ctx, BuiltinFunction::NotEqual, t, zero),
            relation(ctx, BuiltinFunction::GreaterOrEqual, n, zero),
            relation(ctx, BuiltinFunction::Element, n, set(ctx, "Naturals")),
            ctx.construct_builtin(BuiltinFunction::True, &[])?,
        ] {
            assert_eq!(assume(ctx, e, condition)?, e);
        }
        // n > 0 is not proved: 0 is a natural number.
        let positive = relation(ctx, BuiltinFunction::Greater, n, zero);
        assert_eq!(parts(ctx, assume(ctx, e, positive)?), (e, vec![positive]));
        Ok(())
    });
}

#[test]
fn conditions_on_absent_symbols_stay_attached() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let condition = relation(ctx, BuiltinFunction::Greater, y, int(ctx, 0));
        assert_eq!(parts(ctx, assume(ctx, x, condition)?), (x, vec![condition]));
        // Chained: the guards accumulate as one set.
        let other = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 0));
        let twice = assume(ctx, assume(ctx, x, condition)?, other)?;
        assert_eq!(parts(ctx, twice).1.len(), 2);
        Ok(())
    });
}

#[test]
fn a_number_is_not_a_condition() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        for condition in [int(ctx, 3), x, ctx.add(x, int(ctx, 1))?] {
            let error = assume(ctx, x, condition).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        }
        Ok(())
    });
}

#[test]
fn proved_comparison_keeps_the_guards_of_its_arguments() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        // x/x > 0 reduces to 1 > 0 only off the pole.
        let positive = relation(ctx, BuiltinFunction::Greater, quotient(ctx, x)?, zero);
        let condition = relation(ctx, BuiltinFunction::NotEqual, x, zero);
        assert_eq!(parts(ctx, assume(ctx, x, positive)?), (x, vec![condition]));
        Ok(())
    });
}

#[test]
fn a_reciprocal_is_nonzero_only_where_defined() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        let reciprocal = ctx.power(x, int(ctx, -1))?;
        let condition = relation(ctx, BuiltinFunction::NotEqual, reciprocal, zero);
        let first = assume(ctx, zero, condition)?;
        assert_eq!(parts(ctx, first), (zero, vec![condition]));
        // An unrelated new guard cannot discharge the old domain obligation.
        let positive = relation(ctx, BuiltinFunction::Greater, symbol(ctx, "y"), zero);
        assert!(
            parts(ctx, assume(ctx, first, positive)?)
                .1
                .contains(&condition)
        );
        Ok(())
    });
}

#[test]
fn sign_facts_follow_guard_chains_in_either_order() {
    with_ctx(|ctx| {
        let chain: Vec<_> = (0..6)
            .map(|i| member(ctx, &format!("x{i}"), "Reals"))
            .collect();
        let mut guards: Vec<_> = chain
            .windows(2)
            .map(|w| relation(ctx, BuiltinFunction::Greater, w[0], w[1]))
            .collect();
        guards.push(relation(
            ctx,
            BuiltinFunction::Greater,
            chain[5],
            int(ctx, 0),
        ));
        let root = root_of_square(ctx, chain[0])?;
        for reverse in [false, true] {
            if reverse {
                guards.reverse();
            }
            let c = ctx.construct_builtin(BuiltinFunction::And, &guards)?;
            assert_eq!(parts(ctx, assume(ctx, root, c)?).0, chain[0]);
        }
        assert_eq!(root_of_square(ctx, chain[0])?, root);
        Ok(())
    });
}

#[test]
fn membership_known_from_the_branches_keeps_the_condition() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let closed = ctx.construct_builtin(F::False, &[])?;
        let interval = ctx.registry().function("Interval").unwrap();
        let unit = ctx.construct(interval, &[zero, one, closed, closed])?;
        let options = SymbolOptions {
            domain: Some(unit),
            ..SymbolOptions::default()
        };
        let x = ctx.symbol("x", options)?;
        // The declared symbol always has a value in the interval.
        assert_eq!(assume(ctx, one, relation(ctx, F::Element, x, unit))?, one);
        // Without an otherwise branch there is no value for `y <= 0`.
        let positive = relation(ctx, F::Greater, member(ctx, "y", "Reals"), zero);
        let value = ctx.construct_builtin(F::Piecewise, &[x, positive])?;
        let condition = relation(ctx, F::Element, value, unit);
        assert_ne!(assume(ctx, one, condition)?, one);
        Ok(())
    });
}

#[test]
fn membership_in_a_set_that_may_be_undefined_keeps_the_condition() {
    use BuiltinFunction as F;
    with_ctx(|ctx| {
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let finite = ctx.registry().function("FiniteSet").unwrap();
        let known = ctx.construct(finite, &[zero, one])?;
        assert_eq!(
            assume(ctx, one, relation(ctx, F::Element, zero, known))?,
            one
        );
        // `0` is a member, but at `a = 0` there is no set.
        let a = symbol(ctx, "a");
        let members = [zero, ctx.power(a, int(ctx, -1))?];
        let partial = ctx.construct(finite, &members)?;
        let condition = relation(ctx, F::Element, zero, partial);
        assert_ne!(assume(ctx, one, condition)?, one);
        Ok(())
    });
}
