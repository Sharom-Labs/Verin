//! Lean replay. Regular tier: the generated theorems' text, which is
//! deterministic and states the claim exactly. Slow tier (needs
//! `VERIN_LEAN_PROJECT`, a Lean project of this repository with Mathlib
//! built): Lean accepts the theorems, rejects tampered ones, and
//! `certify` reaches `lean_certified`.

use std::path::PathBuf;
use std::sync::Arc;

use verin_api::{AlgebraOperations, CancelOptions, ExpandOptions, FactorOptions, TogetherOptions};
use verin_checking::lean::{
    LeanCertification, lean_certify, lean_certify_with, lean_claim, to_lean,
};
use verin_checking::{record, rewrite_chain};
use verin_kernel::*;
use verin_lean::{Checked, LeanProject, Verdict, VerdictCache};

use crate::support::*;

mod guarded_results;
mod solution_sets;
mod vacuous;

/// `assume(x^y, y = 0)`: the rebuild cites `exponentZero`.
fn zero_exponent_script(ctx: &Ctx<'_>) -> Result<String, Error> {
    let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
    let power = ctx.power(x, y)?;
    let condition = relation(ctx, BuiltinFunction::Equal, y, int(ctx, 0));
    let (result, recording) = record(ctx, |ctx| assume(ctx, power, condition));
    let certificate = recording.certificate(ctx, result?)?;
    to_lean(ctx, &certificate, "zero_exponent")
}

/// `1/x + 1/y`.
fn reciprocals(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let minus_one = int(ctx, -1);
    let x = ctx.power(symbol(ctx, "x"), minus_one)?;
    ctx.add(x, ctx.power(symbol(ctx, "y"), minus_one)?)
}

/// `(x + 1)^2`.
fn square(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    ctx.power(ctx.add(symbol(ctx, "x"), int(ctx, 1))?, int(ctx, 2))
}

/// The certificate `operation` records for its result.
fn certified(
    ctx: &Ctx<'_>,
    e: Expr,
    operation: fn(&Ctx<'_>, Expr) -> Result<Expr, Error>,
) -> Result<Certificate, Error> {
    let (result, recording) = record(ctx, |ctx| operation(ctx, e));
    recording.certificate(ctx, result?)
}

fn expand(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.expand(e, ExpandOptions::default())?)
}

fn together(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.together(e, TogetherOptions::default())
}

#[test]
fn scripts_are_deterministic_and_cite_the_steps_theorems() {
    let first = with_ctx(zero_exponent_script);
    let second = with_ctx(zero_exponent_script);
    assert_eq!(first, second);
    assert!(
        first.contains("theorem zero_exponent (x : ℂ) (y : ℂ)"),
        "{first}"
    );
    assert!(first.contains("Verin.Rules.exponentZero"), "{first}");
    assert!(first.contains("import Verin.Rules.Powers"));
}

#[test]
fn a_polynomial_identity_is_stated_as_an_equation() {
    with_ctx(|ctx| {
        let claim = lean_claim(ctx, &certified(ctx, square(ctx)?, expand)?)?;
        assert_eq!(
            claim.statement,
            "(x : ℂ) :\n    (((1 : ℂ) + x) ^ (2 : ℂ)) = ((1 : ℂ) + ((2 : ℂ) * x) + (x ^ (2 : ℂ)))"
        );
        assert!(claim.proof.contains("ring1"));
        Ok(())
    });
}

#[test]
fn a_rational_identity_states_both_domains() {
    with_ctx(|ctx| {
        let claim = lean_claim(ctx, &certified(ctx, reciprocals(ctx)?, together)?)?;
        // Equal partial values: the same domain, and equal on it.
        assert!(
            claim
                .statement
                .contains("(((x ≠ 0) ∧ (y ≠ 0)) ↔ ((x ≠ 0) ∧ (y ≠ 0))) ∧ ((x ≠ 0) → (y ≠ 0) → "),
            "{}",
            claim.statement
        );
        assert!(claim.proof.contains("field_simp"));
        Ok(())
    });
}

#[test]
fn names_that_are_not_plain_identifiers_are_numbered() {
    with_ctx(|ctx| {
        let odd = symbol(ctx, "sorry");
        let x = symbol(ctx, "x");
        let claim = relation(
            ctx,
            BuiltinFunction::Equal,
            ctx.add(odd, x)?,
            ctx.add(x, odd)?,
        );
        let certificate = rewrite_chain(ctx, claim, &[])?;
        let lean = lean_claim(ctx, &certificate)?;
        assert!(
            lean.statement.contains("(verin_symbol_1 : ℂ)"),
            "{}",
            lean.statement
        );
        assert_eq!(lean.refusal(), None);
        Ok(())
    });
}

#[test]
fn unknown_theorems_have_no_script() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let step = ConstructionStep {
            function: BuiltinFunction::Power.id(),
            arguments: vec![x, int(ctx, 1)],
            output: x,
            conditions: Vec::new(),
            assumed: Vec::new(),
            theorems: vec![theorem("Verin.Rules.noSuchTheorem")],
        };
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &[step])?;
        assert!(to_lean(ctx, &certificate, "unknown").is_err());
        Ok(())
    });
}

/// `lean_certify` with a stand-in for Lean that accepts every theorem:
/// the most Lean's acceptance can raise each certificate to.
fn raised_by_acceptance(
    ctx: &Ctx<'_>,
    certificates: &[Certificate],
) -> Result<LeanCertification, Error> {
    lean_certify_with(ctx, certificates, |claims| {
        Ok(Checked {
            verdicts: vec![Verdict::Accepted; claims.len()],
            cached: 0,
            lean_runs: 0,
        })
    })
}

#[test]
fn an_expansion_whose_claim_is_not_its_payload_has_no_theorem() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let x_plus_one = ctx.add(x, int(ctx, 1))?;
        let input = ctx.multiply(x, x_plus_one)?;
        let result = ctx.add(ctx.power(x, int(ctx, 2))?, x)?;
        let certificate = |claim| Certificate {
            kind: ctx.registry().certificate_kind("expansion").unwrap(),
            claim,
            payload: vec![input, result],
            cites: Vec::new(),
        };
        let bound = certificate(relation(ctx, BuiltinFunction::Equal, input, result));
        // The payload's identity holds, but it does not prove x = x + 1.
        let unbound = certificate(relation(ctx, BuiltinFunction::Equal, x, x_plus_one));
        assert!(lean_claim(ctx, &unbound).is_err());
        let raised = raised_by_acceptance(ctx, &[bound, unbound])?;
        assert_eq!(
            raised.levels,
            [EvidenceLevel::LeanCertified, EvidenceLevel::Unsupported]
        );
        assert!(
            raised.reasons[1]
                .as_ref()
                .unwrap()
                .contains("not the statement")
        );
        Ok(())
    });
}

/// The project named by `VERIN_LEAN_PROJECT`, else this repository's
/// `lean/` when its Mathlib is built. Never a project without a built
/// Mathlib: `lake` would fetch a 7 GB copy.
fn lean_project() -> LeanProject {
    let root = std::env::var_os("VERIN_LEAN_PROJECT")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean"));
    LeanProject::at(&root)
        .expect("set VERIN_LEAN_PROJECT to a Lean project of this repository with Mathlib built")
}

/// Certificates of each kind Lean replay covers.
fn certificates(ctx: &Ctx<'_>) -> Result<Vec<Certificate>, Error> {
    let x = symbol(ctx, "x");
    let difference = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, -1))?;
    let quotient = ctx.multiply(
        difference,
        ctx.power(ctx.add(x, int(ctx, -1))?, int(ctx, -1))?,
    )?;
    Ok(vec![
        certified(ctx, square(ctx)?, expand)?,
        certified(ctx, difference, |ctx, e| {
            ctx.factor(e, FactorOptions::default())
        })?,
        certified(ctx, quotient, |ctx, e| {
            ctx.cancel(e, CancelOptions::default())
        })?,
        certified(ctx, reciprocals(ctx)?, together)?,
        // Construction leaves the product intact; simplifying cancels x².
        certified(
            ctx,
            ctx.add(
                ctx.multiply(x, ctx.add(x, int(ctx, 1))?)?,
                ctx.multiply(int(ctx, -1), ctx.power(x, int(ctx, 2))?)?,
            )?,
            simplify,
        )?,
    ])
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_certifies_identities_cancellations_and_rewrite_chains() {
    let project = lean_project();
    let levels = with_ctx(|ctx| {
        let certificates = certificates(ctx)?;
        let mut scripts = vec![("zero_exponent".to_string(), zero_exponent_script(ctx)?)];
        for (index, certificate) in certificates.iter().enumerate() {
            let name = format!("certificate_{index}");
            scripts.push((name.clone(), to_lean(ctx, certificate, &name)?));
        }
        let certification = lean_certify(ctx, &certificates, &project, None)?;
        Ok((certification, scripts))
    });
    let (certification, scripts) = levels;
    assert_eq!(certification.lean_runs, 1, "{:?}", certification.reasons);
    for (level, reason) in certification.levels.iter().zip(&certification.reasons) {
        assert_eq!(*level, EvidenceLevel::LeanCertified, "{reason:?}");
    }
    // Standalone files run too (as `.to_lean()` users would).
    let scratch = std::env::temp_dir().join(format!("verin-lean-scripts-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).unwrap();
    for (name, script) in scripts {
        let file = scratch.join(format!("{name}.lean"));
        std::fs::write(&file, &script).unwrap();
        let output = std::process::Command::new("lake")
            .args(["env", "lean"])
            .arg(&file)
            .current_dir(&project.root)
            .output()
            .expect("lake must be on PATH (elan)");
        assert!(
            output.status.success(),
            "Lean rejected {name}:\n{script}\n{}",
            String::from_utf8_lossy(&output.stdout)
        );
    }
    let _ = std::fs::remove_dir_all(scratch);
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_rejects_a_tampered_certificate() {
    let project = lean_project();
    let claims = with_ctx(|ctx| {
        let mut certificate = certified(ctx, square(ctx)?, expand)?;
        // (x + 1)^2 = x^2 + 2x + 2: wrong by one.
        let x = symbol(ctx, "x");
        let wrong = ctx.add(
            ctx.add(ctx.power(x, int(ctx, 2))?, ctx.multiply(int(ctx, 2), x)?)?,
            int(ctx, 2),
        )?;
        let honest = lean_claim(ctx, &certificate)?;
        certificate.payload[1] = wrong;
        // The adapter refuses an unbound payload before replay. Bind the
        // false statement as well so Lean must reject the arithmetic.
        assert!(lean_claim(ctx, &certificate).is_err());
        certificate.claim = relation(ctx, BuiltinFunction::Equal, certificate.payload[0], wrong);
        Ok(vec![honest, lean_claim(ctx, &certificate)?])
    });
    let checked = verin_lean::check(&project, &claims, None).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    assert!(matches!(checked.verdicts[1], Verdict::Rejected(_)));
}

#[test]
#[ignore = "slow: runs Lean"]
fn certify_reaches_lean_certified_when_asked_and_repeats_are_cached() {
    let project = lean_project();
    let folder = std::env::temp_dir().join(format!("verin-lean-certify-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let cache = VerdictCache::in_directory(&folder);
    for expected_runs in [1, 0] {
        let certification = with_ctx(|ctx| {
            let certificate = certified(ctx, square(ctx)?, expand)?;
            lean_certify(ctx, &[certificate], &project, Some(&cache))
        });
        assert_eq!(certification.levels, [EvidenceLevel::LeanCertified]);
        assert_eq!(certification.lean_runs, expected_runs);
    }
    let _ = std::fs::remove_dir_all(&folder);
    // Through the settings: `Recording::certify` with minimum_evidence.
    if std::env::var_os("VERIN_LEAN_PROJECT").is_some() {
        let level = with_ctx(|ctx| {
            let settings = Arc::new(Settings {
                minimum_evidence: Some(EvidenceLevel::LeanCertified),
                ..Settings::clone(ctx.settings())
            });
            ctx.with_settings(settings, |ctx| {
                let (result, recording) = record(ctx, |ctx| expand(ctx, square(ctx)?));
                Ok(recording.certify(ctx, result?)?.1)
            })
        });
        assert_eq!(level, EvidenceLevel::LeanCertified);
    }
}

#[test]
fn certify_asks_for_lean_only_when_lean_certified_is_required() {
    with_ctx(|ctx| {
        let (result, recording) = record(ctx, |ctx| expand(ctx, square(ctx)?));
        let (_, level) = recording.certify(ctx, result?)?;
        assert_eq!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}

mod algebra;

mod simplification;

#[test]
fn polynomial_replay_does_not_bind_infinite_or_nonscalar_symbols_as_complex() {
    with_ctx(|ctx| {
        let zero = int(ctx, 0);
        let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
        let closed = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        let interval = ctx.construct(
            ctx.registry().function("Interval").unwrap(),
            &[zero, infinity, closed, closed],
        )?;
        let functions = ctx.construct(
            ctx.registry().function("Functions").unwrap(),
            &[
                ctx.construct(ctx.registry().function("Reals").unwrap(), &[])?,
                int(ctx, 1),
            ],
        )?;
        let interval_symbol = ctx.symbol(
            "t",
            SymbolOptions {
                domain: Some(interval),
                ..SymbolOptions::default()
            },
        )?;
        let function_symbol = ctx.symbol(
            "f",
            SymbolOptions {
                domain: Some(functions),
                ..SymbolOptions::default()
            },
        )?;
        for x in [
            member(ctx, "r", "ExtendedReals"),
            member(ctx, "z", "ExtendedComplexes"),
            interval_symbol,
            function_symbol,
        ] {
            // At infinity x*(x+1)-x² is an indeterminate difference,
            // not x. On function symbols this is not a scalar ring claim.
            let input = ctx.add(
                ctx.multiply(x, ctx.add(x, int(ctx, 1))?)?,
                ctx.multiply(int(ctx, -1), ctx.power(x, int(ctx, 2))?)?,
            )?;
            let certificate = Certificate {
                kind: ctx.registry().certificate_kind("expansion").unwrap(),
                payload: vec![input, x],
                claim: relation(ctx, BuiltinFunction::Equal, input, x),
                cites: Vec::new(),
            };
            assert!(lean_claim(ctx, &certificate).is_err(), "{x:?}");
            assert!(
                !matches!(
                    verin_checking::check_certificate(ctx, &certificate),
                    Ok(EvidenceLevel::VerinProved | EvidenceLevel::LeanCertified)
                ),
                "{x:?}"
            );
            let raised = raised_by_acceptance(ctx, &[certificate])?;
            assert!(!matches!(
                raised.levels[0],
                EvidenceLevel::VerinProved | EvidenceLevel::LeanCertified
            ));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: runs Lean"]
fn lean_does_not_assume_away_a_wrong_rewrite_domain() {
    let claims = with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let one = int(ctx, 1);
        let positive = relation(ctx, BuiltinFunction::Greater, x, int(ctx, 0));
        let above_one = relation(ctx, BuiltinFunction::Greater, x, one);
        let inputs = [Value::Expr(x), Value::Expr(positive)];
        [
            ctx.guarded(x, &[positive])?,
            ctx.guarded(ctx.add(x, one)?, &[positive])?,
            x,
            ctx.guarded(x, &[above_one])?,
        ]
        .into_iter()
        .map(|output| {
            let claim =
                verin_checking::certificate::claim(ctx, "assume", &inputs, &Value::Expr(output))?;
            lean_claim(ctx, &rewrite_chain(ctx, claim, &[])?)
        })
        .collect::<Result<Vec<_>, _>>()
    });
    // Check the emitted theorems directly, without the Rust refutation that
    // would normally stop bad certificates before submission to Lean.
    let checked = verin_lean::check(&lean_project(), &claims, None).unwrap();
    assert_eq!(checked.verdicts[0], Verdict::Accepted);
    assert!(
        checked.verdicts[1..]
            .iter()
            .all(|v| matches!(v, Verdict::Rejected(_))),
        "{:?}",
        checked.verdicts
    );
}

#[test]
fn an_unrelated_certificate_kind_cannot_replay_a_reflexive_equation() {
    with_ctx(|ctx| {
        let one = int(ctx, 1);
        let certificate = Certificate {
            kind: ctx.registry().certificate_kind("derivative").unwrap(),
            claim: ctx.claim_call(BuiltinFunction::Equal, &[one, one])?,
            payload: Vec::new(),
            cites: Vec::new(),
        };
        assert!(lean_claim(ctx, &certificate).is_err());
        Ok(())
    });
}

#[test]
fn an_undecidable_complex_order_cannot_choose_a_piecewise_arm_in_lean() {
    use BuiltinFunction as B;
    with_ctx(|ctx| {
        let z = member(ctx, "z", "Complexes");
        let zero = int(ctx, 0);
        let one = int(ctx, 1);
        let truth = ctx.construct_builtin(B::True, &[])?;
        for operand in [z, ctx.power(z, int(ctx, -1))?] {
            let test = relation(ctx, B::Less, operand, zero);
            let negated = ctx.construct_builtin(B::Not, &[test])?;
            let guarded = ctx.guarded(one, &[negated])?;
            let claim = ctx.claim_call(B::Equal, &[guarded, one])?;
            assert!(lean_claim(ctx, &rewrite_chain(ctx, claim, &[])?).is_err());
            let value = ctx.construct_builtin(B::Piecewise, &[one, test, zero, truth])?;
            let claim = ctx.claim_call(B::Equal, &[value, zero])?;
            assert!(lean_claim(ctx, &rewrite_chain(ctx, claim, &[])?).is_err());
        }
        Ok(())
    });
}
