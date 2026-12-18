//! Placeholders: never workspace names, carrying their domain's facts.

use verin_kernel::*;
use verin_rewriting::{PatternVariableOptions, pattern_variable, pattern_variables};

use crate::support::*;

#[test]
fn a_placeholder_and_a_symbol_with_one_name_coexist() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        // The symbol can still be declared with any domain afterwards.
        let symbol = member(ctx, "a", "Reals");
        assert_ne!(a, symbol);
        assert_eq!(placeholder(ctx, "a"), a);
        Ok(())
    });
}

#[test]
fn everything_above_a_placeholder_contains_a_pattern_variable() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let x = symbol(ctx, "x");
        let sum = add(ctx, &[call(ctx, "f", &[a]), x]);
        assert!(
            ctx.facts(sum)?
                .bits
                .contains(FactBits::HAS_PATTERN_VARIABLE)
        );
        assert!(!ctx.facts(x)?.bits.contains(FactBits::HAS_PATTERN_VARIABLE));
        Ok(())
    });
}

#[test]
fn a_placeholder_carries_its_domain_facts() {
    with_ctx(|ctx| {
        let positive = placeholder_in(ctx, "a", "PositiveReals");
        let facts = ctx.facts(positive)?;
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert!(facts.domain.standard.contains(StandardDomain::REALS));
        let plain = placeholder(ctx, "b");
        assert!(ctx.facts(plain)?.bits.contains(FactBits::SCALAR));
        Ok(())
    });
}

#[test]
fn pattern_variables_splits_names_on_spaces_and_commas() {
    with_ctx(|ctx| {
        let list = pattern_variables(ctx, "a b,c", PatternVariableOptions::default())?;
        let expected = vec![
            placeholder(ctx, "a"),
            placeholder(ctx, "b"),
            placeholder(ctx, "c"),
        ];
        assert_eq!(list, expected);
        Ok(())
    });
}

#[test]
fn bad_names_and_options_raise() {
    with_ctx(|ctx| {
        let options = PatternVariableOptions::default();
        assert!(pattern_variable(ctx, "", options).is_err());
        assert!(pattern_variable(ctx, "a b", options).is_err());
        assert!(pattern_variables(ctx, " , ", options).is_err());
        let not_a_function = PatternVariableOptions {
            matches: Some(int(ctx, 3)),
            ..options
        };
        assert!(pattern_variable(ctx, "a", not_a_function).is_err());
        let not_a_set = PatternVariableOptions {
            domain: Some(int(ctx, 3)),
            ..options
        };
        assert!(pattern_variable(ctx, "a", not_a_set).is_err());
        Ok(())
    });
}
