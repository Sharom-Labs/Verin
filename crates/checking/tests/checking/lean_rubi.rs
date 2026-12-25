//! Opt-in integration of the recorded Rubi answer with the pinned Lean OSR library.

use std::sync::Arc;

use verin_api::{IsCompleteOptions, RewritingOperations};
use verin_checking::lean::{lean_certify, lean_claim};
use verin_checking::{Recording, record};
use verin_kernel::*;
use verin_lean::{LeanProject, Verdict, check};

use crate::support::{member, with_ctx};

fn recorded(ctx: &Ctx<'_>, input: &str) -> Result<(Expr, Arc<Recording>), Error> {
    let x = member(ctx, "x", "Reals");
    let e = verin_parsing::parse(ctx, input, false)?;
    let (answer, trace) = record(ctx, |ctx| {
        let Value::Expr(answer) = ctx.call_named(
            "integrate",
            &[Value::Expr(e), Value::Expr(x), Value::Text("rubi".into())],
        )?
        else {
            unreachable!()
        };
        ctx.force(answer)
    });
    Ok((answer?, trace))
}

fn certificate(ctx: &Ctx<'_>, input: &str) -> Result<Certificate, Error> {
    let (answer, trace) = recorded(ctx, input)?;
    trace.certificate(ctx, answer)
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules and uses the optional OSR Lean project"]
fn rubi_answers_reach_lean_certified() {
    if std::env::var_os("VERIN_OSR_LEAN").is_none_or(|v| v.is_empty()) {
        return;
    }
    with_ctx(|ctx| {
        for name in ["a", "b", "c"] {
            member(ctx, name, "Reals");
        }
        let inputs = [
            "x^3",
            "sin(x)",
            "log(x)",
            "log(x)^2",
            "x*sin(x)",
            "sin(x)+3*cos(x)",
            "(1+2*x^2+3*x^4)^3/x",
            "(2+3*x)^5",
            "(1+x^4)^3/x",
            "1/(x*log(x))",
            "(a+b*x)^10",
            "(2+3*x)^(1/3)",
            "tanh(x)",
        ];
        let mut samples = inputs
            .iter()
            .map(|s| certificate(ctx, s))
            .collect::<Result<Vec<_>, _>>()?;
        let project = LeanProject::at(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-osr"),
        )
        .unwrap();
        // Asking for the same formula without its positive-ray guard is
        // a wider claim. Lean can still prove the positive branch, but
        // that proof must not upgrade evidence on the wider domain.
        let mut wider = samples[2].clone();
        let NodeView::Guarded { value, .. } = ctx.view(wider.payload[2])? else {
            panic!("the real log answer needs a positive-ray guard");
        };
        wider.payload[2] = value;
        wider.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &wider.payload[..3])?;
        let previous = verin_checking::check_certificate(ctx, &wider)?;
        samples.push(wider);
        let checked = lean_certify(ctx, &samples, &project, None)?;
        assert_eq!(checked.levels[inputs.len()], previous);
        assert!(
            checked.reasons[inputs.len()]
                .as_deref()
                .is_some_and(|r| r.starts_with("Lean proved only the real branch")),
            "{:?}",
            checked.reasons[inputs.len()]
        );
        let failures = inputs
            .into_iter()
            .zip(checked.levels)
            .zip(checked.reasons)
            .filter(|((_, level), _)| *level != EvidenceLevel::LeanCertified)
            .collect::<Vec<_>>();
        assert!(failures.is_empty(), "{failures:?}");
        // The installed theorem/ID association is checked in Lean, not
        // merely looked up in the engine's pinned JSON.
        let mut bad = lean_claim(ctx, &samples[0])?;
        bad.proof = bad.proof.replace(
            "OSR.Integration.power_real",
            "OSR.Integration.logMonomial_real",
        );
        let mut changed = lean_claim(ctx, &samples[0])?;
        changed.statement = changed.statement.replace("(3 : ℕ)", "(4 : ℕ)");
        let mut wrong_case = certificate(ctx, "(a+b*x)^10")?;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(wrong_case.payload[2])?
        else {
            panic!("the affine power must handle b = 0 separately");
        };
        assert_eq!(function, BuiltinFunction::Piecewise.id());
        let mut cases = arguments.to_vec();
        cases[0] = wrong_case.payload[1]; // derivative 1 is not a^10 when b = 0.
        wrong_case.payload[2] = ctx.construct_builtin(BuiltinFunction::Piecewise, &cases)?;
        wrong_case.claim =
            ctx.construct_builtin(BuiltinFunction::Tuple, &wrong_case.payload[..3])?;
        let report = check(
            &project,
            &[bad, changed, lean_claim(ctx, &wrong_case)?],
            None,
        )
        .unwrap();
        assert!(
            report
                .verdicts
                .iter()
                .all(|v| matches!(v, Verdict::Rejected(_))),
            "{report:?}"
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: checks the opt-in project named by VERIN_LEAN_PROJECT"]
fn rubi_recording_honours_minimum_lean_evidence() {
    if std::env::var_os("VERIN_OSR_LEAN").is_none_or(|v| v.is_empty())
        || std::env::var_os("VERIN_LEAN_PROJECT").is_none_or(|v| v.is_empty())
    {
        return;
    }
    with_ctx(|ctx| {
        let settings = Arc::new(Settings {
            minimum_evidence: Some(EvidenceLevel::LeanCertified),
            ..Settings::clone(ctx.settings())
        });
        ctx.with_settings(settings, |ctx| {
            let (answer, trace) = recorded(ctx, "sin(x)")?;
            assert_eq!(trace.certify(ctx, answer)?.1, EvidenceLevel::LeanCertified);
            Ok(())
        })
    });
}

fn audit_answer(ctx: &Ctx<'_>, id: &str, c: &Certificate, answer: Expr) -> Result<(), Error> {
    let mut value = answer;
    while let NodeView::Guarded { value: body, .. } = ctx.view(value)? {
        value = body;
    }
    let shape = match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments: [held, ..],
        } if Some(function) == ctx.registry().function("integral") => {
            if Some(held) == c.payload.first() {
                "held_original"
            } else {
                "held_reduced"
            }
        }
        _ => "constructed",
    };
    let steps = match c.payload.get(3).map(|&e| ctx.view(e)).transpose()? {
        Some(NodeView::Call {
            function,
            arguments,
        }) if function == BuiltinFunction::Tuple.id() => arguments.len(),
        _ => 0,
    };
    println!("shape\t{id}\t{shape}\t{steps}");
    for citation in c.cites.iter().skip(1) {
        println!("citation\t{id}\t{}", citation.0);
    }
    Ok(())
}

/// TSV format and per-input budget match the integration coverage survey.
#[test]
#[ignore = "measurement: requires VERIN_RUBI_PROBLEMS and the opt-in Lean project"]
fn lean_coverage_on_rubi_problems() {
    use std::time::Duration;
    use verin_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
    use verin_lean::VerdictCache;
    let (Some(path), Some(project)) = (
        std::env::var_os("VERIN_RUBI_PROBLEMS"),
        std::env::var_os("VERIN_LEAN_PROJECT"),
    ) else {
        return;
    };
    if std::env::var_os("VERIN_OSR_LEAN").is_none_or(|v| v.is_empty()) {
        return;
    }
    let project = LeanProject::at(std::path::Path::new(&project)).unwrap();
    let cache = VerdictCache::from_environment();
    let seconds = std::env::var("VERIN_RUBI_SECONDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let problems = std::fs::read_to_string(path).unwrap();
    let audit = std::env::var_os("VERIN_RUBI_AUDIT").is_some();
    let settings = Arc::new(Settings::default());
    let mut counts = std::collections::BTreeMap::<_, usize>::new();
    // A modest batch bounds the effect of expensive Lean tactics and keeps
    // the union of distinct theorem instances manageable.
    for rows in problems.lines().collect::<Vec<_>>().chunks(24) {
        let mut ids = Vec::new();
        let mut claims = Vec::new();
        for line in rows {
            let workspace = Workspace::new(crate::support::registry());
            let mut row = line.splitn(3, '\t');
            let (id, names, input) = (
                row.next().unwrap(),
                row.next().unwrap(),
                row.next().unwrap(),
            );
            let budget = || {
                Run::new(
                    Limits {
                        time_limit: Some(Duration::from_secs(seconds)),
                        ..Limits::default()
                    },
                    Clock::system(),
                    CancelToken::new(),
                    EngineMemory::new(),
                    1,
                )
            };
            let integrated = workspace.run(settings.clone(), &budget(), |ctx| {
                for name in names.split_whitespace() {
                    member(ctx, name, "Reals");
                }
                certificate(ctx, input)
            });
            let prepared = integrated.and_then(|c| {
                workspace.run(settings.clone(), &budget(), |ctx| {
                    let Some(&answer) = c.payload.get(2) else {
                        return Ok(None);
                    };
                    if audit {
                        audit_answer(ctx, id, &c, answer)?;
                    }
                    if !ctx.is_complete(answer, IsCompleteOptions::default())? {
                        return Ok(None);
                    }
                    let level = verin_checking::check_certificate(ctx, &c)?;
                    let claim = lean_claim(ctx, &c);
                    Ok(Some((level, claim)))
                })
            });
            let status = match prepared {
                Ok(Some((level, Ok(claim)))) if level != EvidenceLevel::Failed => {
                    ids.push(id);
                    claims.push(claim);
                    continue;
                }
                Ok(Some((_, Err(error)))) => {
                    println!("reason\t{id}\t{}", error.message);
                    "no_replay"
                }
                Ok(Some(_)) => "failed_checker",
                Ok(None) => "incomplete",
                Err(error) => {
                    println!("reason\t{id}\t{}", error.message);
                    "error"
                }
            };
            *counts.entry(status).or_default() += 1;
            println!("{id}\t{status}");
        }
        let checked = check(&project, &claims, cache.as_ref()).unwrap();
        for (id, verdict) in ids.into_iter().zip(checked.verdicts) {
            let status = match verdict {
                Verdict::Accepted => "accepted",
                Verdict::Rejected(reason) => {
                    println!("reason\t{id}\t{}", reason.replace('\n', " "));
                    "rejected"
                }
            };
            *counts.entry(status).or_default() += 1;
            println!("{id}\t{status}");
        }
    }
    println!("Lean Rubi sample: {counts:?}");
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules"]
fn the_whole_derivative_theorem_concludes_the_real_branch() {
    with_ctx(|ctx| {
        let mut c = certificate(ctx, "log(x)")?;
        let NodeView::Guarded { value, .. } = ctx.view(c.payload[2])? else {
            panic!("expected a positive-ray guard");
        };
        c.payload[2] = value;
        c.claim = ctx.claim_call(BuiltinFunction::Tuple, &c.payload[..3])?;
        let statement = lean_claim(ctx, &c)?.statement;
        let (_, conclusion) = statement.split_once("(nhds verin_t)) : ").unwrap();
        assert!(
            conclusion.contains("(0 : ℝ) < verin_v") && conclusion.contains("HasDerivAt"),
            "{statement}"
        );
        Ok(())
    });
}
