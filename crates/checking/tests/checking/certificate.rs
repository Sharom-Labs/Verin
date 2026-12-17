use cedar_checking::{REWRITE_CHAIN, record, rewrite_chain, rewrite_chain_steps};
use cedar_kernel::*;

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
            &["Cedar.Rules.exponentZero"],
        );
        guarded.conditions = vec![relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0))];
        let steps = vec![
            step(ctx, vec![x, int(ctx, 1)], x, &["Cedar.Rules.exponentOne"]),
            guarded,
            step(ctx, vec![y, int(ctx, 1)], y, &["Cedar.Rules.exponentOne"]),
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
                theorem("Cedar.Rules.exponentOne"),
                theorem("Cedar.Rules.exponentZero")
            ]
        );
        assert_eq!(rewrite_chain_steps(ctx, &certificate)?, steps);
        Ok(())
    });
}

#[test]
fn the_kind_is_registered_with_its_format_version() {
    let registry = registry();
    let kind = registry.certificate_kind(REWRITE_CHAIN).unwrap();
    let descriptor = registry.certificate_kind_descriptor(kind).unwrap();
    assert_eq!(
        descriptor.format_version,
        cedar_checking::certificate::REWRITE_CHAIN_VERSION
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
        assert_eq!(level, EvidenceLevel::CedarProved);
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
        assert!(!certificate.cites.is_empty());
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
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
