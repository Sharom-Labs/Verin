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
        let inputs = [
            "x^3",
            "sin(x)",
            "log(x)",
            "log(x)^2",
            "x*sin(x)",
            "sin(x)+3*cos(x)",
        ];
        let samples = inputs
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
            return Ok(());
        }
        let project = LeanProject::at(
            &std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean-osr"),
        )
        .unwrap();
        let checked = lean_certify(ctx, &samples, &project, None)?;
        for ((input, level), reason) in inputs.into_iter().zip(checked.levels).zip(checked.reasons)
        {
            assert_eq!(level, EvidenceLevel::LeanCertified, "{input}: {reason:?}");
        }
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
    let workspace = Workspace::new(crate::support::registry());
    let settings = Arc::new(Settings::default());
    let mut counts = std::collections::BTreeMap::<_, usize>::new();
    // A modest batch bounds the effect of expensive Lean tactics and keeps
    // the union of distinct theorem instances manageable.
    for rows in problems.lines().collect::<Vec<_>>().chunks(64) {
        let mut ids = Vec::new();
        let mut claims = Vec::new();
        for line in rows {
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
                    if !ctx.is_complete(c.payload[2], IsCompleteOptions::default())? {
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
