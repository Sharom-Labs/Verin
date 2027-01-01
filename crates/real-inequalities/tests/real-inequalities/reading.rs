//! Conditions of the engine as statements about polynomials.

use std::sync::Arc;

use verin_real_inequalities::{Statement, read_condition};
use verin_rewriting::Decision;

use crate::engine::*;
use crate::support::{holds_always, rational};

fn with_ctx<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let workspace = Workspace::new(registry());
    let run = Run::unlimited();
    workspace
        .run(Arc::new(Settings::default()), &run, body)
        .unwrap()
}

/// Reads a condition in the one symbol `x`, whose domain is `domain`.
fn read(domain: Option<&str>, text: &str) -> Option<Statement> {
    with_ctx(|ctx| {
        let domain = match domain {
            Some(name) => Some(ctx.parse(name, ParseOptions::default())?),
            None => None,
        };
        let options = SymbolOptions {
            domain,
            ..SymbolOptions::default()
        };
        let x = ctx.symbol("x", options)?;
        let condition = ctx.parse(text, ParseOptions::default())?;
        read_condition(ctx, condition, &[x])
    })
}

#[test]
fn a_pole_is_where_a_condition_is_undefined() {
    let _test = verin_test_support::start();
    let statement = read(Some("Reals"), "x + 1/x >= 2").unwrap();
    for (value, defined, holds) in [(-1, true, false), (0, false, false), (1, true, true)] {
        let point = [rational(value, 1)];
        let run = Run::unlimited();
        assert_eq!(statement.defined.holds_at(&point, &run).unwrap(), defined);
        assert_eq!(statement.holds.holds_at(&point, &run).unwrap(), holds);
    }
}

#[test]
#[ignore = "slow: many conditions"]
fn an_inequality_that_holds_where_it_is_defined() {
    let _test = verin_test_support::start();
    let statement = read(Some("Reals"), "x**2 + 1/x**2 >= 2").unwrap();
    assert!(holds_always(&statement.holds_where_defined(), 1));
    assert!(!holds_always(&statement.holds, 1));
}

#[test]
fn other_domains_and_functions_are_refused() {
    let _test = verin_test_support::start();
    assert!(read(None, "x**2 >= 0").is_none());
    assert!(read(Some("Integers"), "x**2 > 2").is_none());
    assert!(read(Some("Reals"), "exp(x) > 1").is_none());
}

#[test]
fn nested_powers_of_huge_degree_are_refused() {
    let _test = verin_test_support::start();
    assert!(read(Some("Reals"), "(x**64 + 1)**3 > 0").is_some());
    assert!(read(Some("Reals"), "((x**64 + 1)**64 + 1)**64 > 0").is_none());
}

#[test]
fn a_statement_agrees_with_the_engine_at_rational_points() {
    let _test = verin_test_support::start();
    let run = Run::unlimited();
    for text in [
        "(x - 1)**-2 > 1",
        "1/(x - 1) <= x/(x + 2)",
        "(x**2 - 1)/(x - 1) != 2",
        "(x > 1) ∨ (1/x < -1)",
        "¬((x >= 0) ∧ (x**3 < x))",
    ] {
        let statement = read(Some("Reals"), text).unwrap();
        for value in ["-1/2", "0", "1"] {
            // A pole is an error there.
            let expected = with_ctx(|ctx| {
                let at = text.replace('x', &format!("({value})"));
                let Ok(condition) = ctx.parse(&at, ParseOptions::default()) else {
                    return Ok(None);
                };
                Ok(match verin_rewriting::decide_condition(ctx, condition)? {
                    Decision::Everywhere(value) | Decision::WhereDefined(value) => Some(value),
                    Decision::Unknown => None,
                })
            });
            let (numerator, denominator) = value.split_once('/').unwrap_or((value, "1"));
            let point = [rational(
                numerator.parse().unwrap(),
                denominator.parse().unwrap(),
            )];
            let defined = statement.defined.holds_at(&point, &run).unwrap();
            let holds = statement.holds.holds_at(&point, &run).unwrap();
            match expected {
                Some(expected) if defined => assert_eq!(holds, expected, "{text} at {value}"),
                Some(_) => {}
                None => assert!(!defined, "{text} at {value}"),
            }
            assert!(defined || !holds);
        }
    }
}
