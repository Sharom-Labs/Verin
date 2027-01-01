//! Associative-commutative matching for `add` and `multiply`.

use verin_kernel::*;

use crate::support::*;

#[test]
fn two_placeholders_split_a_sum_in_every_way() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let terms: Vec<Expr> = ["x", "y", "z"].iter().map(|n| symbol(ctx, n)).collect();
        let found = all_matches(ctx, add(ctx, &[a, b]), add(ctx, &terms), 100);
        // Ordered splits of three terms into two nonempty parts.
        assert_eq!(found.len(), 6);
        for bindings in &found {
            assert_eq!(add(ctx, bindings), add(ctx, &terms));
        }
        Ok(())
    });
}

#[test]
fn a_literal_term_is_removed_and_the_rest_bound() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let found = all_matches(ctx, add(ctx, &[x, a]), add(ctx, &[x, y, z]), 10);
        assert_eq!(found, vec![vec![add(ctx, &[y, z])]]);
        assert!(all_matches(ctx, add(ctx, &[x, a]), add(ctx, &[y, z]), 10).is_empty());
        Ok(())
    });
}

#[test]
fn defaults_match_missing_terms_and_factors() {
    with_ctx(|ctx| {
        let a = optional(ctx, "a", 0);
        let b = optional(ctx, "b", 1);
        let x = symbol(ctx, "x");
        let pattern = add(ctx, &[a, multiply(ctx, &[b, x])]);
        let found = all_matches(ctx, pattern, x, 10);
        assert_eq!(
            sorted(ctx, found[0].clone()),
            sorted(ctx, vec![int(ctx, 0), int(ctx, 1)])
        );
        let subject = add(ctx, &[multiply(ctx, &[int(ctx, 3), x]), int(ctx, 2)]);
        let found = all_matches(ctx, pattern, subject, 10);
        assert_eq!(
            sorted(ctx, found[0].clone()),
            sorted(ctx, vec![int(ctx, 2), int(ctx, 3)])
        );
        Ok(())
    });
}

#[test]
fn a_default_that_is_not_the_identity_never_matches_falsely() {
    with_ctx(|ctx| {
        let a = optional(ctx, "a", 5);
        let x = symbol(ctx, "x");
        let g = call(ctx, "g", &[x]);
        // `5 + g(x)` is not `g(x)`, so the default cannot stand in.
        assert!(all_matches(ctx, add(ctx, &[a, g]), g, 10).is_empty());
        Ok(())
    });
}

#[test]
fn a_rubi_shaped_integrand_matches() {
    with_ctx(|ctx| {
        let x = placeholder(ctx, "x");
        let m = optional(ctx, "m", 1);
        let n = optional(ctx, "n", 1);
        let a = optional(ctx, "a", 0);
        let b = optional(ctx, "b", 1);
        let linear = add(ctx, &[a, multiply(ctx, &[b, x])]);
        let integrand = multiply(ctx, &[power(ctx, x, m), power(ctx, linear, n)]);
        let pattern = call(ctx, "integrate", &[integrand, x]);

        let t = symbol(ctx, "t");
        let subject_linear = add(ctx, &[int(ctx, 1), multiply(ctx, &[int(ctx, 3), t])]);
        let subject_integrand = multiply(
            ctx,
            &[
                power(ctx, t, int(ctx, 2)),
                power(ctx, subject_linear, int(ctx, 5)),
            ],
        );
        let subject = call(ctx, "integrate", &[subject_integrand, t]);
        let found = all_matches(ctx, pattern, subject, 1);
        // Placeholders are numbered by first occurrence; check by value.
        let expected = vec![t, int(ctx, 2), int(ctx, 1), int(ctx, 3), int(ctx, 5)];
        assert_eq!(sorted(ctx, found[0].clone()), sorted(ctx, expected));
        // `t * (1 + 3 t)`: both exponents default to 1.
        let plain = multiply(ctx, &[t, subject_linear]);
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "integrate", &[plain, t]), 1).len(),
            1
        );
        Ok(())
    });
}

#[test]
fn a_placeholder_bound_earlier_takes_exactly_its_value() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let pattern = add(ctx, &[call(ctx, "f", &[a]), a]);
        let subject = add(ctx, &[call(ctx, "f", &[x]), x]);
        assert_eq!(all_matches(ctx, pattern, subject, 10), vec![vec![x]]);
        let other = add(ctx, &[call(ctx, "f", &[x]), y]);
        assert!(all_matches(ctx, pattern, other, 10).is_empty());
        Ok(())
    });
}

#[test]
fn a_factor_that_is_not_the_call_is_never_taken_for_its_argument() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let n = member(ctx, "n", "Naturals");
        let pattern = multiply(ctx, &[call(ctx, "factorial", &[a]), b]);
        // `factorial(-1)` is undefined, and nobody asked for it.
        let subject = multiply(ctx, &[int(ctx, -1), call(ctx, "factorial", &[n])]);
        let found = all_matches(ctx, pattern, subject, 10);
        assert_eq!(found.len(), 1);
        assert_eq!(
            sorted(ctx, found[0].clone()),
            sorted(ctx, vec![int(ctx, -1), n])
        );
        Ok(())
    });
}
