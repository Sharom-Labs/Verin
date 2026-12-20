use verin_checking::{REWRITE_CHAIN, record, rewrite_chain, rewrite_chain_steps};
use verin_kernel::*;

use crate::support::*;

fn step(ctx: &Ctx<'_>, arguments: Vec<Expr>, output: Expr, theorems: &[&str]) -> ConstructionStep {
    let _ = ctx;
    ConstructionStep {
        function: BuiltinFunction::Power.id(),
        arguments,
        output,
        conditions: Vec::new(),
        assumed: Vec::new(),
        theorems: theorems.iter().map(|name| theorem(name)).collect(),
    }
}

#[test]
fn steps_survive_a_rewrite_chain_unchanged() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let mut guarded = step(
            ctx,
            vec![x, int(ctx, 0)],
            int(ctx, 1),
            &["Verin.Rules.exponentZero"],
        );
        guarded.conditions = vec![relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0))];
        let steps = vec![
            step(ctx, vec![x, int(ctx, 1)], x, &["Verin.Rules.exponentOne"]),
            guarded,
            step(ctx, vec![y, int(ctx, 1)], y, &["Verin.Rules.exponentOne"]),
        ];
        let claim = relation(ctx, BuiltinFunction::Equal, x, x);
        let certificate = rewrite_chain(ctx, claim, &steps)?;
        assert_eq!(
            Some(certificate.kind),
            ctx.registry().certificate_kind(REWRITE_CHAIN)
        );
        assert_eq!(certificate.claim, claim);
        // Cites are sorted, without duplicates.
        assert_eq!(
            certificate.cites,
            vec![
                theorem("Verin.Rules.exponentOne"),
                theorem("Verin.Rules.exponentZero")
            ]
        );
        assert_eq!(rewrite_chain_steps(ctx, &certificate)?, steps);
        Ok(())
    });
}

#[test]
fn an_external_citation_does_not_prove_a_false_step() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let wrong = ctx.add(x, int(ctx, 1))?;
        let claim = relation(ctx, BuiltinFunction::Equal, x, wrong);
        let mislabeled = step(
            ctx,
            vec![x, int(ctx, 1)],
            wrong,
            &["OSR.Algebra.powOne_complex"],
        );
        let certificate = rewrite_chain(ctx, claim, &[mislabeled])?;
        let error = verin_checking::check_certificate(ctx, &certificate).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::ClaimRefuted { .. }));
        Ok(())
    });
}

#[test]
fn the_kind_is_registered_with_its_format_version() {
    let _test = verin_test_support::start();
    let registry = registry();
    let kind = registry.certificate_kind(REWRITE_CHAIN).unwrap();
    let descriptor = registry.certificate_kind_descriptor(kind).unwrap();
    assert_eq!(
        descriptor.format_version,
        verin_checking::certificate::REWRITE_CHAIN_VERSION
    );
}

#[test]
fn a_simplify_certificate_claims_equality() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (result, recording) = record(ctx, |ctx| simplify(ctx, x));
        let result = result?;
        let (certificate, level) = recording.certify(ctx, result)?;
        assert_eq!(
            certificate.claim,
            relation(ctx, BuiltinFunction::Equal, x, result)
        );
        assert!(certificate.payload.is_empty());
        assert_eq!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn an_assume_certificate_cites_the_rules_the_rebuild_used() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let (result, recording) = record(ctx, |ctx| assume(ctx, root, condition));
        let result = result?;
        let (certificate, level) = recording.certify(ctx, result)?;
        assert!(!certificate.payload.is_empty(), "{:?}", recording.steps());
        assert!(
            certificate
                .cites
                .contains(&theorem("Verin.Rules.nonnegativeTower"))
        );
        // State the original comparison under the hypothesis, not the
        // reflexive comparison obtained by rewriting its left-hand side.
        let equation = relation(ctx, BuiltinFunction::Equal, root, x);
        let implication = relation(ctx, BuiltinFunction::Implies, condition, equation);
        assert_eq!(certificate.claim, ctx.guarded(implication, &[condition])?);
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn certifying_a_recorded_assumption_honors_the_minimum_evidence() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, fraction(ctx, 1, 2))?;
        let condition = relation(ctx, BuiltinFunction::GreaterOrEqual, x, int(ctx, 0));
        let (result, recording) = record(ctx, |ctx| assume(ctx, root, condition));
        let result = result?;
        let settings = std::sync::Arc::new(Settings {
            minimum_evidence: Some(EvidenceLevel::VerinProved),
            ..ctx.settings().as_ref().clone()
        });
        let error = ctx
            .with_settings(settings, |ctx| recording.certify(ctx, result))
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InsufficientEvidence));
        Ok(())
    });
}

#[test]
fn a_value_no_operation_returned_has_no_certificate() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (_, recording) = record(ctx, |ctx| simplify(ctx, x));
        let error = recording.certificate(ctx, int(ctx, 7)).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn a_replace_matching_claim_is_conditional_on_its_rules() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let a = ctx.call_named(
            "pattern_variable",
            &[
                Value::Text("a".into()),
                Value::Nothing,
                Value::Nothing,
                Value::Nothing,
            ],
        )?;
        let Value::Expr(a) = a else {
            panic!("a placeholder is an expression")
        };
        let subject = ctx.power(x, int(ctx, 2))?;
        // A false rule: applying it must not count as a bug in Verin.
        let arguments = [
            Value::Expr(subject),
            Value::List(vec![Value::Expr(ctx.power(a, int(ctx, 2))?)]),
            Value::Expr(ctx.power(a, int(ctx, 3))?),
            Value::Nothing,
        ];
        let (result, recording) = record(ctx, |ctx| {
            match ctx.call_named("replace_matching", &arguments)? {
                Value::Expr(e) => Ok::<Expr, Error>(e),
                _ => panic!("replace_matching returns an expression"),
            }
        });
        let result = result?;
        assert_eq!(result, ctx.power(x, int(ctx, 3))?);
        let (certificate, level) = recording.certify(ctx, result)?;
        let NodeView::Call { function, .. } = ctx.view(certificate.claim)? else {
            panic!("the claim is a call")
        };
        assert_eq!(function, BuiltinFunction::Implies.id());
        assert_ne!(level, EvidenceLevel::VerinProved);
        Ok(())
    });
}
