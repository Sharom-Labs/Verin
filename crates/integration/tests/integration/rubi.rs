//! `method="rubi"`: Rubi's rules certified in Lean (OpenSymbolicRules).
//! Every test here loads the pinned rules once per process (tens of
//! milliseconds in test builds), so all are in the slow tier.

use crate::engine::*;
use crate::support::*;
use cedar_checking::{RecordedStep, record};

const REAL: &[(&str, &str)] = &[("x", "Reals"), ("a", "Reals"), ("b", "Reals")];

fn rubi(symbols: &[(&str, &str)], input: &str) -> String {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        Ok(text(ctx, integrate_with(ctx, e, "x", "rubi")?))
    })
}

/// The answer, its evidence, and the theorems its certificate cites.
fn certified(symbols: &[(&str, &str)], input: &str) -> (String, EvidenceLevel, Vec<String>) {
    with_plain_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let x = parse(ctx, "x");
        let (answer, recording) = record(ctx, |ctx| integrate_with(ctx, e, "x", "rubi"));
        let answer = answer?;
        let cites = recording
            .steps()
            .into_iter()
            .filter_map(|s| match s {
                RecordedStep::Operation(op) => op.certificate,
                _ => None,
            })
            .flat_map(|c| c.cites.into_iter().map(|t| t.0.to_string()))
            .collect();
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        let level = check(
            ctx,
            &[Value::Expr(e), Value::Expr(x), Value::Text("rubi".into())],
            &Value::Expr(answer),
        )?;
        Ok((text(ctx, answer), level, cites))
    })
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn real_answers_differentiate_back_and_cite_the_osr_theorems() {
    for (input, answer, theorem) in [
        ("x^3", "x⁴/4", "OSR.Integration.power_real"),
        ("sin(x)", "-cos(x)", "OSR."),
        // Real log's rule speaks only where x > 0: the answer says so.
        (
            "log(x)",
            "-x + x·log(x)  (x > 0)",
            "OSR.Integration.logMonomial_real",
        ),
        ("x*sin(x)", "-x·cos(x) + sin(x)", "OSR."),
        ("sin(x)^2", "x/2 - sin(2·x)/4", "OSR."),
    ] {
        let (found, level, cites) = certified(REAL, input);
        assert_eq!(found, answer, "{input}");
        assert!(
            matches!(
                level,
                EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
            ),
            "{input}: {level:?}"
        );
        assert!(
            cites
                .iter()
                .any(|c| c == "Cedar.Rules.antiderivativeCertificate")
        );
        assert!(
            cites
                .iter()
                .any(|c| c.starts_with(theorem) && c.ends_with("_real")),
            "{input}: {cites:?}"
        );
        assert!(
            cites
                .iter()
                .all(|c| !c.starts_with("OSR.") || c.ends_with("_real")),
            "{cites:?}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_undecided_condition_on_a_parameter_splits_the_cases() {
    // (a + b·x)^5 needs b ≠ 0, unknown for a real symbol b: the answer
    // holds for b ≠ 0, and b = 0 is integrated again.
    let (answer, level, _) = certified(REAL, "(a+b*x)^5");
    assert_eq!(
        answer,
        "Piecewise((x·a⁵, b = 0), otherwise=(b·x + a)⁶/(6·b))"
    );
    assert_ne!(level, EvidenceLevel::Failed);
    assert_eq!(rubi(REAL, "(2+3*x)^5"), "(3·x + 2)⁶/18");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_nonzero_condition_is_solved_for_a_parameter() {
    // ∫ 1/√(a + b x + c x²) needs b² − 4ac ≠ 0, solved for a where c ≠ 0;
    // c = 0 comes first. The generic answer holds under both.
    let answer = rubi(
        &[
            ("x", "Reals"),
            ("a", "Reals"),
            ("b", "Reals"),
            ("c", "Reals"),
        ],
        "1/sqrt(a+b*x+c*x^2)",
    );
    assert!(
        answer.starts_with(
            "Piecewise((x/√a, c = 0 ∧ b = 0), ((2·√(b·x + a)/b  (b·x + a > 0)), c = 0), (integral("
        ),
        "{answer}"
    );
    assert!(answer.contains("a = b²/(4·c)"), "{answer}");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn real_rules_need_real_parameters() {
    // sin(c + d·x) over ℝ: with a complex d the real theorem says nothing.
    assert_eq!(
        rubi(&[("x", "Reals"), ("d", "Complexes")], "sin(d*x)"),
        "integral(sin(d·x), x)"
    );
    // With a real d, the rule's condition d ≠ 0 splits the cases.
    let (answer, level, cites) = certified(&[("x", "Reals"), ("d", "Reals")], "sin(d*x)");
    assert_eq!(answer, "Piecewise((0, d = 0), otherwise=-cos(d·x)/d)");
    assert_eq!(level, EvidenceLevel::NumericallyChecked);
    assert!(
        cites
            .iter()
            .any(|c| c.starts_with("OSR.") && c.ends_with("_real"))
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_complex_variable_uses_only_rules_certified_over_the_complex_numbers() {
    // ∫ log(x) = x log x − x is refuted over ℂ (the cut); a rule certified
    // over ℂ leads to an answer that carries the cut as a guard.
    let (answer, level, cites) = certified(&[], "log(x)");
    assert_eq!(answer, "x·(log(x) - 1)  (¬(x ∈ NonpositiveReals), x ≠ 0)");
    assert_eq!(level, EvidenceLevel::CedarProved);
    let osr: Vec<&String> = cites.iter().filter(|c| c.starts_with("OSR.")).collect();
    assert!(
        !osr.is_empty() && osr.iter().all(|c| c.ends_with("_complex")),
        "{cites:?}"
    );
    assert_eq!(rubi(&[], "x^3"), "x⁴/4");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn a_misspelled_method_lists_rubi() {
    with_plain_ctx(|ctx| {
        let e = parse(ctx, "x");
        let x = parse(ctx, "x");
        let error = ctx.call_named(
            "integrate",
            &[Value::Expr(e), Value::Expr(x), Value::Text("rubbi".into())],
        );
        assert!(format!("{:?}", error.unwrap_err()).contains("rubi"));
        Ok(())
    });
}

/// Coverage over Rubi's own test problems (not a test: a measurement).
/// `CEDAR_RUBI_PROBLEMS` names a file of `id<TAB>symbols<TAB>integrand`
/// lines (symbols real, `x` real); prints one line per problem and a summary.
/// `CEDAR_RUBI_SECONDS` sets the time limit per problem (default 2).
#[test]
#[ignore = "measurement: run by hand with CEDAR_RUBI_PROBLEMS"]
fn coverage_on_rubi_problems() {
    use std::time::{Duration, Instant};
    let Ok(path) = std::env::var("CEDAR_RUBI_PROBLEMS") else {
        return;
    };
    let problems = std::fs::read_to_string(path).unwrap();
    let seconds = std::env::var("CEDAR_RUBI_SECONDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let (mut total, mut rubi_complete, mut auto_complete, mut only_rubi, mut refuted) =
        (0, 0, 0, 0, 0);
    let mut levels = std::collections::BTreeMap::new();
    for line in problems.lines() {
        let mut parts = line.split('\t');
        let (id, symbols, input) = (
            parts.next().unwrap(),
            parts.next().unwrap(),
            parts.next().unwrap(),
        );
        total += 1;
        let limits = Limits {
            time_limit: Some(Duration::from_secs(seconds)),
            ..Limits::default()
        };
        let run = Run::new(
            limits,
            Clock::system(),
            CancelToken::new(),
            EngineMemory::new(),
            1,
        );
        let workspace = Workspace::new(crate::engine::registry());
        let outcome = workspace.run(std::sync::Arc::new(Settings::default()), &run, |ctx| {
            let mut declared = vec![("x", "Reals")];
            declared.extend(
                symbols
                    .split(' ')
                    .filter(|s| !s.is_empty())
                    .map(|s| (s, "Reals")),
            );
            declare(ctx, &declared);
            let e = ctx.parse(input, ParseOptions::default())?;
            let x = parse(ctx, "x");
            let started = Instant::now();
            let by_rubi = integrate_with(ctx, e, "x", "rubi")?;
            let rubi_time = started.elapsed();
            let rubi_done = ctx.is_complete(by_rubi, IsCompleteOptions::default())?;
            let by_auto = integrate_with(ctx, e, "x", "auto")?;
            let auto_done = ctx.is_complete(by_auto, IsCompleteOptions::default())?;
            let level = if rubi_done {
                let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                format!(
                    "{:?}",
                    check(
                        ctx,
                        &[Value::Expr(e), Value::Expr(x), Value::Text("rubi".into())],
                        &Value::Expr(by_rubi)
                    )?
                )
            } else {
                "-".into()
            };
            Ok::<_, Error>((rubi_done, auto_done, level, rubi_time, text(ctx, by_rubi)))
        });
        match outcome {
            Ok((rubi_done, auto_done, level, time, answer)) => {
                rubi_complete += usize::from(rubi_done);
                auto_complete += usize::from(auto_done);
                only_rubi += usize::from(rubi_done && !auto_done);
                *levels.entry(level.clone()).or_insert(0) += 1;
                println!(
                    "{id}\t{rubi_done}\t{auto_done}\t{level}\t{:.1}ms\t{input}\t{answer}",
                    time.as_secs_f64() * 1e3
                );
            }
            Err(error) => {
                let message = format!("{error:?}");
                if message.contains("Refuted") {
                    refuted += 1;
                }
                println!(
                    "{id}\terror\t\t\t\t{input}\t{}",
                    message.lines().next().unwrap_or_default()
                );
            }
        }
    }
    println!(
        "SUMMARY total {total} rubi_complete {rubi_complete} auto_complete {auto_complete} only_rubi {only_rubi} refuted {refuted} levels {levels:?}"
    );
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_answer_is_guarded_to_the_region_its_theorems_speak_for() {
    // ∫ 1/(x log x) = log|log x| holds for x > 0 only: for x < 0, log(x) is
    // not real and the real rule says nothing (found by Rubi's test problems:
    // without the guard the checker refuted the answer).
    let (answer, level, _) = certified(REAL, "1/(x*log(x))");
    assert_eq!(answer, "log(|log(x)|)  (x > 0, x ≠ 0, log(x) ≠ 0)");
    assert_ne!(level, EvidenceLevel::Failed);
}

/// Uses the same three-column input as coverage_on_rubi_problems. Join
/// on problem id, not row number (timeouts must not shift the sample).
#[test]
#[ignore = "local OSR catalogue and coverage corpus"]
fn survey_on_rubi_problems() {
    let (Ok(file), Ok(path)) = (
        std::env::var("CEDAR_RUBI_CATALOGUE"),
        std::env::var("CEDAR_RUBI_PROBLEMS"),
    ) else {
        return;
    };
    let data =
        cedar_osr::format::ruleset::read_ruleset(&std::fs::read_to_string(file).unwrap()).unwrap();
    let survey = cedar_integration::rubi_survey::Survey::new(&data);
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let mut parts = line.split('\t');
        let id = parts.next().unwrap();
        let symbols = parts.next().unwrap();
        let input = parts.next().unwrap();
        with_plain_ctx(|ctx| {
            let mut declared = vec![("x", "Reals")];
            declared.extend(symbols.split_whitespace().map(|s| (s, "Reals")));
            declare(ctx, &declared);
            let e = ctx.parse(input, ParseOptions::default())?;
            let hits = survey.matches(ctx, e, parse(ctx, "x"))?;
            println!("problem\t{id}\t{}", hits.len());
            for (name, fractional) in hits {
                let r = data.rule(name).unwrap();
                println!(
                    "hit\t{id}\t{name}\t{fractional}\t{}",
                    r.is_refuted(cedar_osr::Domain::Real)
                );
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn fractional_primitives_differentiate_on_the_cited_domain() {
    for (symbols, input, guard, proof) in [
        (REAL, "sqrt(x)", "x > 0", "power_real"),
        (
            REAL,
            "(2+3*x)^(-2/3)",
            "3·x + 2 > 0",
            "linearPowerNondeg_real",
        ),
        (REAL, "x^(4/3)*log(x)", "x > 0", "powerLogLinearNondeg_real"),
        (
            &[][..],
            "sqrt(x)",
            "¬(x ∈ NonpositiveReals)",
            "power_complex",
        ),
        (
            &[][..],
            "(2+3*x)^(-2/3)",
            "¬(3·x + 2 ∈ NonpositiveReals)",
            "linearPowerNondeg_complex",
        ),
        (
            &[][..],
            "x^(4/3)*log(x)",
            "¬(x ∈ NonpositiveReals)",
            "rubi312r5Nondeg_complex",
        ),
    ] {
        let (answer, level, cites) = certified(symbols, input);
        assert!(answer.contains(guard), "{input}: {answer} {cites:?}");
        assert_eq!(level, EvidenceLevel::CedarProved, "{answer} {cites:?}");
        let name = format!("Cedar.Rules.Rubi.{proof}");
        assert!(
            cites.contains(&name) && cedar_checking::theorems::is_known_theorem(&name),
            "{cites:?}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn mixed_powers_keep_each_base_and_parameter_case() {
    for (input, proof, guards) in [
        ("x*sqrt(2+x^2)", "rubi1132r3Nondeg_real", &["x ≠ 0"][..]),
        (
            "x^2*(1+x^2)^(-5/2)",
            "rubi1132r6Nondeg_real",
            &["x ≠ 0"][..],
        ),
        (
            "(1+x)^(-1/2)*(1+2*x)^(-3/2)",
            "linLinPow_real",
            &["x + 1 > 0", "2·x + 1 > 0"][..],
        ),
        ("x^a", "power_real", &["a = -1", "log(|x|)", "x > 0"][..]),
    ] {
        let (answer, level, cites) = certified(REAL, input);
        assert!(guards.iter().all(|g| answer.contains(g)), "{answer}");
        assert!(
            matches!(
                level,
                EvidenceLevel::CedarProved | EvidenceLevel::NumericallyChecked
            ),
            "{level:?} {answer}"
        );
        assert!(
            cites.contains(&format!("Cedar.Rules.Rubi.{proof}")),
            "{answer} {cites:?}"
        );
    }
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn an_integer_recurrence_does_not_certify_a_fractional_match() {
    // Only p=1 of the complex log recurrence was proved. The p=2
    // instance cannot borrow that citation even though p itself is integral.
    let (answer, _, cites) = certified(&[], "x^(4/3)*log(x)^2");
    assert!(answer.starts_with("integral("), "{answer} {cites:?}");
    assert!(!cites.iter().any(|c| c.starts_with("Cedar.Rules.Rubi.")));
}
