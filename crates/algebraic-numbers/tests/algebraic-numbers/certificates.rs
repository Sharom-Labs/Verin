//! Exact root certificates with Sturm intervals and complex rectangles.

use crate::engine::*;
use verin_checking::{RecordedStep, check_certificate, record};

use crate::support::*;

/// Records `body` and returns the level of its one certificate, after
/// `tamper` (which may change the payload).
fn certificate_level(
    ties: bool,
    body: impl FnOnce(&Ctx<'_>) -> Result<(), Error>,
    tamper: impl FnOnce(&Ctx<'_>, &mut Vec<Expr>) -> Result<(), Error>,
) -> EvidenceLevel {
    with_ctx(|ctx| {
        let (result, recording) = record(ctx, body);
        result?;
        let mut certificates: Vec<Certificate> = recording
            .steps()
            .into_iter()
            .filter_map(|step| match step {
                RecordedStep::Operation(step) => step.certificate,
                RecordedStep::Construction(_) => None,
            })
            .filter(|certificate| {
                ctx.registry().certificate_kind("root_isolation") == Some(certificate.kind)
            })
            .collect();
        assert_eq!(certificates.len(), 1);
        let mut certificate = certificates.remove(0);
        // The payload includes all boxes even for an indexed or real-only result.
        let mut real = false;
        let mut complex = false;
        for &factor in &certificate.payload[4..certificate.payload.len() - 2] {
            let NodeView::Call { arguments, .. } = ctx.view(factor)? else {
                panic!("expected factor tuple")
            };
            for &area in &arguments[2..] {
                let NodeView::Call { arguments, .. } = ctx.view(area)? else {
                    panic!("expected box tuple")
                };
                match arguments.len() {
                    2 => real = true,
                    4 => complex = true,
                    _ => panic!("invalid box"),
                }
            }
        }
        for t in &certificate.cites {
            assert!(verin_format::theorems::is_known_theorem(&t.0));
        }
        let cited = |name: &str| certificate.cites.iter().any(|t| t.0 == name);
        assert_eq!(cited("Verin.Rules.realRootIsolationCertificate"), real);
        assert_eq!(
            cited("Verin.Rules.complexRootIsolationCertificate"),
            complex
        );
        assert_eq!(cited("Verin.Rules.conjugatePairSum"), ties);
        assert_eq!(cited("Verin.Rules.equalRealPartOrder"), ties);
        tamper(ctx, &mut certificate.payload)?;
        // Exercise the checker, not the unrelated claim-binding guard.
        certificate.claim = ctx.claim_call(BuiltinFunction::Tuple, &certificate.payload)?;
        check_certificate(ctx, &certificate)
    })
}

fn all_roots_level(polynomial: &'static str, ties: bool) -> EvidenceLevel {
    certificate_level(
        ties,
        move |ctx| {
            let p = parse(ctx, polynomial);
            let x = parse(ctx, "x");
            ctx.all_roots(p, x, AllRootsOptions::default())?;
            Ok(())
        },
        |_, _| Ok(()),
    )
}

#[test]
fn complex_nodes_are_proved() {
    assert_eq!(
        all_roots_level("x^3 - x - 1", false),
        EvidenceLevel::VerinProved
    );
}

#[test]
#[ignore = "slow: exhausts the contraction proposals for a false box"]
fn a_disjoint_complex_box_cannot_replace_an_isolating_box() {
    let level = certificate_level(
        false,
        |ctx| {
            ctx.all_roots(
                parse(ctx, "x^2 + 1"),
                parse(ctx, "x"),
                AllRootsOptions::default(),
            )?;
            Ok(())
        },
        |ctx, payload| {
            let NodeView::Call { arguments, .. } = ctx.view(payload[4])? else {
                panic!("factor tuple");
            };
            let mut factor = arguments.to_vec();
            // Move the positive rectangle beyond its root i.
            let ends = ["-1/2", "1/2", "2", "3"].map(|s| parse(ctx, s));
            factor[3] = ctx.construct_builtin(BuiltinFunction::Tuple, &ends)?;
            payload[4] = ctx.construct_builtin(BuiltinFunction::Tuple, &factor)?;
            Ok(())
        },
    );
    assert_eq!(level, EvidenceLevel::Failed);
}

#[test]
fn radicals_are_proved() {
    // Roots (1 ± √5)/2.
    assert_eq!(
        all_roots_level("x^2 - x - 1", false),
        EvidenceLevel::VerinProved
    );
}

fn real_selection(input: &str) {
    let level = certificate_level(
        false,
        |ctx| {
            let p = parse(ctx, input);
            let x = parse(ctx, "x");
            ctx.real_roots(p, x, RealRootsOptions::default())?;
            Ok(())
        },
        |_, _| Ok(()),
    );
    assert_eq!(level, EvidenceLevel::VerinProved);
}

#[test]
fn real_selection_with_complex_multiplicities_is_proved() {
    real_selection("(x - 1)*(x^2 + 1)^2");
}

#[test]
#[ignore = "slow: isolates the roots of a cubic"]
fn real_selection_from_a_repeated_cubic_is_proved() {
    real_selection("(2*x - 1)*(x^3 - x - 1)^2");
}

#[test]
#[ignore = "slow: about 1 ms of certificate checking (budget is 1 ms)"]
fn an_indexed_complex_root_is_proved() {
    let level = certificate_level(
        false,
        |ctx| {
            root_of(ctx, "(x^3 - x - 1)*(2*x - 1)", 2)?;
            Ok(())
        },
        |_, _| Ok(()),
    );
    assert_eq!(level, EvidenceLevel::VerinProved);
}

#[test]
#[ignore = "slow: about 1.1 ms in debug builds"]
fn equal_real_parts_of_different_pairs_are_ordered() {
    // ±ⅈ and ±2ⅈ: boxes cannot order ⅈ before -2ⅈ.
    assert_eq!(
        all_roots_level("(x^2 + 1)*(x^2 + 4)", true),
        EvidenceLevel::VerinProved
    );
}

#[test]
#[ignore = "slow: about 1 ms of certificate checking (budget is 1 ms)"]
fn a_swapped_value_fails() {
    let level = certificate_level(
        false,
        |ctx| {
            let p = parse(ctx, "x^3 - 2");
            let x = parse(ctx, "x");
            ctx.all_roots(p, x, AllRootsOptions::default())?;
            Ok(())
        },
        |ctx, payload| {
            let NodeView::Call { arguments, .. } = ctx.view(payload[2])? else {
                panic!("values are a tuple");
            };
            let mut values = arguments.to_vec();
            values.swap(1, 2);
            payload[2] = ctx.construct_builtin(BuiltinFunction::Tuple, &values)?;
            Ok(())
        },
    );
    assert_eq!(level, EvidenceLevel::Failed);
}

#[test]
#[ignore = "slow: four conjugate pairs sharing irrational real parts"]
fn irrational_projections_are_ordered() {
    // ±√2 ± i and ±√2 ± i√2. The tie is between different quartics.
    assert_eq!(
        all_roots_level("x^8-2*x^6+25*x^4-32*x^2+144", true),
        EvidenceLevel::VerinProved
    );
}

#[test]
fn repeated_real_factors_give_the_ordered_multiset() {
    assert_eq!(
        all_roots_level("x*(x^2-2)^2", false),
        EvidenceLevel::VerinProved
    );
}

#[test]
#[ignore = "slow: compares a rational root with both radicals"]
fn repeated_real_factors_beside_a_rational_root_give_the_ordered_multiset() {
    assert_eq!(
        all_roots_level("(2*x-1)*(x^2-2)^2", false),
        EvidenceLevel::VerinProved
    );
}
#[test]
fn all_real_cubic_nodes_are_proved() {
    assert_eq!(
        all_roots_level("x^3-3*x+1", false),
        EvidenceLevel::VerinProved
    );
}

/// Rebind all boxes for the single factor, leaving the values unchanged.
fn intervals(p: &'static str, boxes: &[(&str, &str)]) -> EvidenceLevel {
    certificate_level(
        false,
        |ctx| {
            ctx.all_roots(parse(ctx, p), parse(ctx, "x"), AllRootsOptions::default())?;
            Ok(())
        },
        |ctx, payload| {
            let NodeView::Call { arguments, .. } = ctx.view(payload[4])? else {
                panic!("factor tuple")
            };
            let mut f = arguments[..2].to_vec();
            for &(l, r) in boxes {
                f.push(
                    ctx.construct_builtin(BuiltinFunction::Tuple, &[parse(ctx, l), parse(ctx, r)])?,
                );
            }
            payload[4] = ctx.construct_builtin(BuiltinFunction::Tuple, &f)?;
            Ok(())
        },
    )
}

#[test]
fn strict_boxes_can_touch_at_a_zero_of_the_derivative() {
    assert_eq!(
        intervals("x^2-2", &[("-2", "0"), ("0", "2")]),
        EvidenceLevel::VerinProved
    );
}

#[test]
fn a_root_on_the_boundary_is_not_strictly_isolated() {
    assert_eq!(
        intervals("2*x-1", &[("0", "1/2")]),
        EvidenceLevel::Inconclusive
    );
}

#[test]
fn the_checked_product_must_be_the_claimed_polynomial() {
    let level = certificate_level(
        false,
        |ctx| {
            ctx.all_roots(
                parse(ctx, "x^2-2"),
                parse(ctx, "x"),
                AllRootsOptions::default(),
            )?;
            Ok(())
        },
        |ctx, payload| {
            payload[0] = parse(ctx, "(#1 ↦ #1^2-3)");
            Ok(())
        },
    );
    assert_eq!(level, EvidenceLevel::Failed);
}

#[test]
#[ignore = "slow: records the isolation of repeated and moderate-degree binomials"]
fn small_binomials_keep_real_root_certificates() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let kind = ctx.registry().certificate_kind("root_isolation").unwrap();
        for (polynomial, count) in [("(x^2-2)^33", 66), ("x^65-2", 1)] {
            let p = parse(ctx, polynomial);
            let (roots, recording) = record(ctx, |ctx| ctx.real_roots(p, x, Default::default()));
            assert_eq!(roots?.len(), count);
            // The high-degree checker may decline these certificates; the
            // operation must preserve the isolation data for replay.
            assert!(
                recording.steps().into_iter().any(|step| {
                    matches!(step, RecordedStep::Operation(step)
                    if step.certificate.as_ref().is_some_and(|certificate| certificate.kind == kind))
                }),
                "{polynomial}"
            );
        }
        Ok(())
    });
}
