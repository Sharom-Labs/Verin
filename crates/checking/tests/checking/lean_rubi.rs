//! Opt-in integration of the recorded Rubi answer with the pinned Lean OSR library.

use cedar_api::{IsCompleteOptions, RewritingOperations};
use cedar_checking::lean::{lean_certify, lean_claim};
use cedar_checking::record;
use cedar_kernel::*;
use cedar_lean::{LeanProject, Verdict, check};

use crate::support::{member, with_ctx};

fn certificate(ctx: &Ctx<'_>, input: &str) -> Result<Certificate, Error> {
    let x = member(ctx, "x", "Reals");
    let e = cedar_parsing::parse(ctx, input, false)?;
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
    trace.certificate(ctx, answer?)
}

#[test]
#[ignore = "slow: loads the pinned Rubi rules and uses the optional OSR Lean project"]
fn rubi_answers_reach_lean_certified() {
    if std::env::var_os("CEDAR_OSR_LEAN").is_none_or(|v| v.is_empty()) {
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
        ];
        let mut samples = inputs
            .iter()
            .map(|s| certificate(ctx, s))
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(folder) = std::env::var_os("CEDAR_RUBI_DUMP") {
            for (i, certificate) in samples.iter().enumerate() {
                match cedar_checking::lean::to_lean(ctx, certificate, "sample") {
                    Ok(script) => std::fs::write(
                        std::path::Path::new(&folder).join(format!("sample{i}.lean")),
                        script,
                    )
                    .unwrap(),
                    Err(error) => eprintln!("{}: {}", inputs[i], error.message),
                }
            }
            for (i, input) in [
                "arctan(2*x)/(1+4*x^2)^2",
                "arcsin(x)^2*x",
                "(1+x)^2*(2+arcsin(2*x))^2",
                "1/sqrt(2*x^2+3*x^4)",
                "(1+2*x^2+3*x^4)^3/(2*x)",
                "x^2*(2+sin(x^(-2)))",
                "(3+x^2)^2*sin(1/x^2)",
                "(1+x^4)^3/x",
            ]
            .into_iter()
            .enumerate()
            {
                match certificate(ctx, input)
                    .and_then(|c| cedar_checking::lean::to_lean(ctx, &c, "sample"))
                {
                    Ok(script) => std::fs::write(
                        std::path::Path::new(&folder).join(format!("probe{i}.lean")),
                        script,
                    )
                    .unwrap(),
                    Err(error) => eprintln!("probe{i} {input}: {}", error.message),
                }
            }
            return Ok(());
        }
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
        let previous = cedar_checking::check_certificate(ctx, &wider)?;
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
        let report = check(&project, &[bad, changed], None).unwrap();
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

/// TSV format and per-input budget match the integration coverage survey.
#[test]
#[ignore = "measurement: requires CEDAR_RUBI_PROBLEMS and the opt-in Lean project"]
fn lean_coverage_on_rubi_problems() {
    use cedar_execution::{CancelToken, Clock, EngineMemory, Limits, Run};
    use cedar_lean::VerdictCache;
    use std::{sync::Arc, time::Duration};
    let (Some(path), Some(project)) = (
        std::env::var_os("CEDAR_RUBI_PROBLEMS"),
        std::env::var_os("CEDAR_LEAN_PROJECT"),
    ) else {
        return;
    };
    if std::env::var_os("CEDAR_OSR_LEAN").is_none_or(|v| v.is_empty()) {
        return;
    }
    let project = LeanProject::at(std::path::Path::new(&project)).unwrap();
    let cache = VerdictCache::from_environment();
    let seconds = std::env::var("CEDAR_RUBI_SECONDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2);
    let problems = std::fs::read_to_string(path).unwrap();
    let settings = Arc::new(Settings::default());
    let mut counts = std::collections::BTreeMap::<_, usize>::new();
    // A modest batch bounds the effect of expensive Lean tactics and keeps
    // the union of distinct theorem instances manageable.
    for rows in problems.lines().collect::<Vec<_>>().chunks(512) {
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
                    if !ctx.is_complete(answer, IsCompleteOptions::default())? {
                        return Ok(None);
                    }
                    let level = cedar_checking::check_certificate(ctx, &c)?;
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
