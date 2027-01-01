use verin_summation::infinite::hypergeometric::{Condition, Theorem};
use verin_summation::sums::{
    Indefinite, Infinite, Method, Requirement, indefinite_sum, infinite_sum,
};

use crate::engine::*;
use crate::support::{parse, with_ctx};

/// The value of an indefinite sum at small `n`, compared with the terms.
fn assert_indefinite(text: &str, from: i64) {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        let summand = parse(ctx, text);
        let Indefinite::Value(answer) = indefinite_sum(ctx, summand, n, from)? else {
            panic!("no value for {text}");
        };
        assert!(answer.requirements.is_empty(), "{text}: {answer:?}");
        let mut total = parse(ctx, "0");
        for index in from..from + 5 {
            let at = ctx.integer(Integer::from_i64(index))?;
            let value = verin_rewriting::substitute(ctx, answer.value, &[(n, at)])?;
            let difference = ctx.add(value, ctx.multiply(parse(ctx, "-1"), total)?)?;
            let difference = ctx.call_named("simplify", &[Value::Expr(difference)])?;
            assert_eq!(
                difference,
                Value::Expr(parse(ctx, "0")),
                "{text} at {index}"
            );
            total = ctx.add(
                total,
                verin_rewriting::substitute(ctx, summand, &[(n, at)])?,
            )?;
        }
        Ok(())
    });
}

#[test]
fn indefinite_sums_agree_with_their_terms() {
    assert_indefinite("n*factorial(n)", 0);
    assert_indefinite("n^2*2^n", 0);
    assert_indefinite("(-3)^n*n", 1);
    assert_indefinite("1/(n*(n + 2))", 1);
}

#[test]
fn what_has_no_telescoper_is_said_to_have_none() {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        for text in ["1/n", "factorial(n)", "2^n/n"] {
            assert_eq!(
                indefinite_sum(ctx, parse(ctx, text), n, 1)?,
                Indefinite::NoTelescoper { exhaustive: true },
                "{text}"
            );
        }
        // For a symbol, special values such as 1 are not covered.
        assert_eq!(
            indefinite_sum(ctx, parse(ctx, "a^n/n"), n, 1)?,
            Indefinite::NoTelescoper { exhaustive: false }
        );
        assert_eq!(
            indefinite_sum(ctx, parse(ctx, "sin(n)"), n, 1)?,
            Indefinite::Unsupported
        );
        assert_eq!(
            indefinite_sum(ctx, parse(ctx, "1/(n - 4)"), n, 1)?,
            Indefinite::Undefined { index: 4 }
        );
        Ok(())
    });
}

/// Only what the formula itself needs: `a ≠ 1` for `Σ aⁿ`, which is then
/// right for `a = 0` too, and no pole for `Σ 1/((n+a)(n+a+1))`, where the
/// second factor follows from the first.
#[test]
fn a_formula_carries_the_conditions_it_needs_and_no_others() {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        for (text, from, expected) in [
            ("a^n", 0, Requirement::Nonzero(parse(ctx, "a - 1"))),
            (
                "1/((n + a)*(n + a + 1))",
                1,
                Requirement::NoIntegerRoot {
                    polynomial: parse(ctx, "n + a"),
                    from: 1,
                },
            ),
        ] {
            let Indefinite::Value(answer) = indefinite_sum(ctx, parse(ctx, text), n, from)? else {
                panic!("no value for {text}");
            };
            assert_eq!(answer.requirements, [expected], "{text}");
        }
        Ok(())
    });
}

fn method(ctx: &Ctx<'_>, text: &str, from: i64) -> Result<Infinite, Error> {
    infinite_sum(ctx, parse(ctx, text), parse(ctx, "n"), from)
}

#[test]
fn infinite_sums_choose_their_method() {
    with_ctx(|ctx| {
        for (text, from, expected) in [
            ("1/(n^2 + 1)", 0, Method::Polygamma),
            ("(-1)^n/(n + 1)", 0, Method::Polygamma),
            ("n/factorial(n + 1)", 1, Method::Telescoping),
            ("1/factorial(n)", 0, Method::Theorem(Theorem::Exponential)),
            (
                "factorial(2*n)^2/(factorial(n)^4*32^n)",
                0,
                // ₂F₁(1/2, 1/2; 1; 1/2)
                Method::Theorem(Theorem::GaussSecond),
            ),
        ] {
            let Infinite::Value(answer) = method(ctx, text, from)? else {
                panic!("no value for {text}");
            };
            assert_eq!(answer.method, expected, "{text}");
            assert!(answer.requirements.is_empty(), "{text}: {answer:?}");
        }
        Ok(())
    });
}

#[test]
fn divergence_and_poles_are_reported() {
    with_ctx(|ctx| {
        assert_eq!(method(ctx, "1/n", 1)?, Infinite::Divergent);
        assert_eq!(method(ctx, "factorial(n)/2^n", 0)?, Infinite::Divergent);
        assert_eq!(
            method(ctx, "factorial(2*n)/(factorial(n)^2*4^n)", 0)?,
            Infinite::Divergent
        );
        assert_eq!(method(ctx, "1/n^2", 0)?, Infinite::Undefined { index: 0 });
        Ok(())
    });
}

/// `Σ aⁿ/n!` is `exp(a)` for every `a`; `Σ aⁿ` needs `|a| < 1`.
#[test]
fn conditions_on_the_argument() {
    with_ctx(|ctx| {
        let Infinite::Value(answer) = method(ctx, "a^n", 0)? else {
            panic!("no value");
        };
        assert!(
            answer
                .requirements
                .contains(&Requirement::Hypothesis(Condition::InUnitDisk(parse(
                    ctx, "a"
                ))))
        );
        Ok(())
    });
}

/// Harmonic numbers written as sums.
#[test]
fn nested_sums() {
    with_ctx(|ctx| {
        let options = SymbolOptions {
            domain: Some(parse(ctx, "Integers")),
            ..SymbolOptions::default()
        };
        let n = ctx.symbol("n", options)?;
        let harmonic = parse(ctx, "sum(1/i, i, (1, n))");
        let found = indefinite_sum(ctx, harmonic, n, 1)?;
        assert!(matches!(found, Indefinite::Value(_)), "{found:?}");
        let summand = parse(ctx, "sum(1/i, i, (1, n))/n");
        assert_eq!(infinite_sum(ctx, summand, n, 1)?, Infinite::Divergent);
        let summand = parse(ctx, "sum(1/i, i, (1, n))/(n*(n + 1))");
        let found = infinite_sum(ctx, summand, n, 1)?;
        assert!(matches!(found, Infinite::Value(_)), "{found:?}");
        Ok(())
    });
}

/// A rational factor below the line counts next to a power, too.
#[test]
fn divisors_beside_powers_are_kept() {
    with_ctx(|ctx| {
        assert_eq!(
            method(ctx, "1/(n*2^n)", 0)?,
            Infinite::Undefined { index: 0 }
        );
        Ok(())
    });
}

/// `(a² - 1)/(a - 1)` is no term for `a = 1`, though it cancels.
#[test]
fn a_divisor_that_cancels_stays_a_condition() {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        for (text, condition) in [("n*(a^2 - 1)/(a - 1)", "a - 1"), ("n/(b/(b*n + 1))", "b")] {
            let Indefinite::Value(answer) = indefinite_sum(ctx, parse(ctx, text), n, 1)? else {
                panic!("no value for {text}");
            };
            let condition = Requirement::Nonzero(parse(ctx, condition));
            assert!(answer.requirements.contains(&condition), "{answer:?}");
        }
        Ok(())
    });
}

/// `Σ_{i=1}^n n i` is not `Σ_{i=1}^n i²`.
#[test]
fn a_nested_sum_that_depends_on_the_index_is_not_read() {
    with_ctx(|ctx| {
        let options = SymbolOptions {
            domain: Some(parse(ctx, "Integers")),
            ..SymbolOptions::default()
        };
        let n = ctx.symbol("n", options)?;
        let summand = parse(ctx, "sum(1/(i + n), i, (1, n))");
        assert_eq!(indefinite_sum(ctx, summand, n, 1)?, Indefinite::Unsupported);
        Ok(())
    });
}

/// `Σ_{n≥3} 1/(n² + a)` exists for `a = -4`, where a cotangent at the roots
/// ±2 does not.
#[test]
fn a_value_exists_where_the_sum_does() {
    with_ctx(|ctx| {
        let Infinite::Value(answer) = method(ctx, "1/(n^2 + a)", 3)? else {
            panic!("no value");
        };
        let at = [(parse(ctx, "a"), parse(ctx, "-4"))];
        assert!(verin_rewriting::substitute(ctx, answer.value, &at).is_ok());
        Ok(())
    });
}

/// `(√3 - √2)(√3 + √2) = 1`, which the formula for independent numbers
/// does not know: it would divide by zero.
#[test]
fn numbers_with_a_relation_have_no_wrong_formula() {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        let text = "(sqrt(3) - sqrt(2))^n*(sqrt(3) + sqrt(2))^n";
        assert_eq!(
            indefinite_sum(ctx, parse(ctx, text), n, 0)?,
            Indefinite::NoTelescoper { exhaustive: false }
        );
        assert_eq!(
            method(ctx, text, 0)?,
            Infinite::Undecided { converges: None }
        );
        Ok(())
    });
}

/// It converges for every other `a`, and diverges for `a = 0`.
#[test]
fn convergence_for_most_parameters_is_not_claimed_for_all() {
    with_ctx(|ctx| {
        let options = SymbolOptions {
            domain: Some(parse(ctx, "Integers")),
            ..SymbolOptions::default()
        };
        let n = ctx.symbol("n", options)?;
        let text = "(-1)^n*n*sum(1/i, i, (1, n))/((n + 5)*(a*n + 3))";
        assert_eq!(
            infinite_sum(ctx, parse(ctx, text), n, 2)?,
            Infinite::Undecided { converges: None }
        );
        Ok(())
    });
}

/// By Gauss's theorem, with `Γ(a + 1/2)` below the line: the sum is zero at
/// its poles, and the quotient has no value there.
#[test]
fn the_poles_of_a_written_value_are_conditions() {
    with_ctx(|ctx| {
        let text = "factorial(2*n)/(factorial(n)^2*4^n*(n + a))";
        let Infinite::Value(answer) = method(ctx, text, 0)? else {
            panic!("no value");
        };
        let pole = Condition::NotNonpositiveInteger(parse(ctx, "(2*a + 1)/2"));
        assert!(
            answer.requirements.contains(&Requirement::Hypothesis(pole)),
            "{answer:?}"
        );
        Ok(())
    });
}

/// `1/(n + a)` is the quotient `(a)ₙ/(a+1)ₙ`, and Saalschütz's theorem for
/// `a = -N` is about a series that ends, which this one never does.
#[test]
fn a_theorem_for_series_that_end_is_not_used_for_others() {
    with_ctx(|ctx| {
        let text = "factorial(2*n)^2/(factorial(n)^4*16^n*(n + a))";
        assert_eq!(
            method(ctx, text, 0)?,
            Infinite::Undecided { converges: None }
        );
        Ok(())
    });
}

/// More work than is allowed is no statement about the sum.
#[test]
fn the_work_limit_is_no_absence() {
    with_ctx(|ctx| {
        let n = parse(ctx, "n");
        assert_eq!(
            indefinite_sum(ctx, parse(ctx, "1/(n*(n + 1000000))"), n, 1)?,
            Indefinite::NoTelescoper { exhaustive: false }
        );
        Ok(())
    });
}
