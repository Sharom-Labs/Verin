//! Syntactic matching: literals, repeated placeholders, constraints.

mod commutative;

use verin_kernel::*;
use verin_rewriting::{PatternVariableOptions, pattern_variable};

use crate::support::*;

#[test]
fn a_call_pattern_binds_its_arguments() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let gy = call(ctx, "g", &[y]);
        let matches = all_matches(ctx, call(ctx, "f", &[a, b]), call(ctx, "f", &[x, gy]), 10);
        assert_eq!(matches, vec![vec![x, gy]]);
        assert!(all_matches(ctx, call(ctx, "f", &[a, b]), call(ctx, "g", &[x, y]), 10).is_empty());
        assert!(all_matches(ctx, call(ctx, "f", &[a, b]), call(ctx, "f", &[x]), 10).is_empty());
        Ok(())
    });
}

#[test]
fn a_repeated_placeholder_matches_only_identical_pieces() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let pattern = call(ctx, "f", &[a, a]);
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "f", &[x, x]), 10).len(),
            1
        );
        assert!(all_matches(ctx, pattern, call(ctx, "f", &[x, y]), 10).is_empty());
        Ok(())
    });
}

#[test]
fn a_domain_admits_only_proved_members() {
    with_ctx(|ctx| {
        let a = placeholder_in(ctx, "a", "PositiveReals");
        let pattern = call(ctx, "f", &[a]);
        let positive = member(ctx, "p", "PositiveReals");
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "f", &[int(ctx, 2)]), 10).len(),
            1
        );
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "f", &[positive]), 10).len(),
            1
        );
        let x = symbol(ctx, "x");
        assert!(all_matches(ctx, pattern, call(ctx, "f", &[x]), 10).is_empty());
        assert!(all_matches(ctx, pattern, call(ctx, "f", &[int(ctx, -2)]), 10).is_empty());
        Ok(())
    });
}

#[test]
fn extended_complexes_admit_complex_infinity_but_not_signed_infinities() {
    with_ctx(|ctx| {
        let a = placeholder_in(ctx, "a", "ExtendedComplexes");
        let pattern = call(ctx, "f", &[a]);
        let matches = |e: Expr| all_matches(ctx, pattern, call(ctx, "f", &[e]), 10).len();
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let complex_infinity = ctx.construct_builtin(BuiltinFunction::ComplexInfinity, &[])?;
        assert_eq!(matches(int(ctx, 2)), 1);
        assert_eq!(matches(complex_infinity), 1);
        assert_eq!(matches(infinity), 0);
        assert_eq!(matches(member(ctx, "x", "ExtendedReals")), 0);
        Ok(())
    });
}

#[test]
fn the_default_domain_is_the_complex_numbers() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let pattern = call(ctx, "f", &[a]);
        // A condition is not a complex number.
        let condition = relation(ctx, BuiltinFunction::Less, symbol(ctx, "x"), int(ctx, 1));
        assert!(all_matches(ctx, pattern, call(ctx, "f", &[condition]), 10).is_empty());
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "f", &[int(ctx, 1)]), 10).len(),
            1
        );
        Ok(())
    });
}

#[test]
fn matches_restricts_by_head() {
    with_ctx(|ctx| {
        let options = PatternVariableOptions {
            matches: Some(function(ctx, "g")),
            ..PatternVariableOptions::default()
        };
        let a = pattern_variable(ctx, "a", options)?;
        let pattern = call(ctx, "f", &[a]);
        let x = symbol(ctx, "x");
        let g = call(ctx, "g", &[x]);
        assert_eq!(
            all_matches(ctx, pattern, call(ctx, "f", &[g]), 10),
            vec![vec![g]]
        );
        let h = call(ctx, "h", &[x]);
        assert!(all_matches(ctx, pattern, call(ctx, "f", &[h]), 10).is_empty());
        Ok(())
    });
}

#[test]
fn a_default_lets_an_ordered_call_be_absent() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let n = optional(ctx, "n", 1);
        let pattern = power(ctx, a, n);
        let x = symbol(ctx, "x");
        // `x` is `x^1`.
        assert_eq!(all_matches(ctx, pattern, x, 10), vec![vec![x, int(ctx, 1)]]);
        let square = power(ctx, x, int(ctx, 2));
        let found = all_matches(ctx, pattern, square, 10);
        assert_eq!(found[0], vec![x, int(ctx, 2)]);
        Ok(())
    });
}

#[test]
fn associative_ordered_matching_binds_contiguous_parts_without_reversing_them() {
    with_ctx(|ctx| {
        let (a, b) = (placeholder(ctx, "a"), placeholder(ctx, "b"));
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        let subject = call(ctx, "chain", &[x, y, z]);
        let pattern = call(ctx, "chain", &[a, b]);
        assert_eq!(
            all_matches(ctx, pattern, subject, 10),
            vec![
                vec![x, call(ctx, "chain", &[y, z])],
                vec![call(ctx, "chain", &[x, y]), z],
            ]
        );
        assert!(all_matches(ctx, call(ctx, "chain", &[z, a]), subject, 10).is_empty());
        assert!(
            all_matches(ctx, call(ctx, "chain", &[a, y, b]), subject, 10).contains(&vec![x, z])
        );
        Ok(())
    });
}

#[test]
fn wide_ordered_arguments_bind_the_last_placeholder() {
    match_last(300);
}

#[test]
#[ignore = "slow: ordered matching across a very wide row"]
fn ordered_matching_does_not_use_a_frame_per_sibling() {
    match_last(512);
    match_last(1_024);
    match_last(20_000);
}

fn match_last(width: usize) {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let mut items = vec![x; width];
        items.push(placeholder(ctx, "last"));
        let pattern = call(ctx, "f", &items);
        *items.last_mut().unwrap() = y;
        let subject = call(ctx, "f", &items);
        assert_eq!(all_matches(ctx, pattern, subject, 2), vec![vec![y]]);
        Ok(())
    });
}

#[test]
fn a_default_that_makes_the_pattern_undefined_does_not_match() {
    with_ctx(|ctx| {
        let pattern = power(ctx, placeholder(ctx, "a"), optional(ctx, "n", -1));
        assert!(all_matches(ctx, pattern, int(ctx, 0), 10).is_empty());
        Ok(())
    });
}
