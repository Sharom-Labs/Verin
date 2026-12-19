//! Steps cite their rules; results certify.
use crate::support::*;
use verin::*;
use verin_checking::record;

fn certify(symbols: &[(&str, &str)], input: &str) -> (Vec<String>, EvidenceLevel) {
    with_ctx(|ctx| {
        declare(ctx, symbols);
        let e = parse(ctx, input);
        let (result, recording) = record(ctx, |ctx| ctx.simplify(e, SimplifyOptions::default()));
        let (certificate, level) = recording.certify(ctx, result?)?;
        Ok((
            certificate.cites.iter().map(|t| t.0.to_string()).collect(),
            level,
        ))
    })
}

#[test]
#[ignore = "slow: certifies the trigonometric rewrite by independent numerical checks"]
fn rule_steps_cite_lean_theorems() {
    let (cites, level) = certify(&[], "sin(x)^2 + cos(x)^2 + y");
    assert_eq!(cites, ["Verin.Rules.simplifySinSquare"]);
    assert!(level <= EvidenceLevel::NumericallyChecked, "{level:?}");
}

#[test]
#[ignore = "slow: independently checks the branch-sensitive logarithm rewrite"]
fn logarithm_rule_cites_its_lean_theorem() {
    let (cites, _) = certify(&[("p", "PositiveReals")], "log(p) + log(y)");
    assert_eq!(cites, ["Verin.Rules.simplifyLogAddPositive"]);
}

#[test]
fn rational_results_are_proved_exactly() {
    let (cites, level) = certify(&[], "(x^2 - 1)/(x - 1)");
    assert!(cites.is_empty());
    assert_eq!(level, EvidenceLevel::VerinProved);
}

#[test]
fn fu_angle_addition_checks_in_euler_coordinates() {
    with_ctx(|ctx| {
        let input = parse(ctx, "sin(x)*cos(y) + cos(x)*sin(y)");
        let expected = parse(ctx, "sin(x+y)");
        let options = SimplifyOptions {
            method: methods(&["trig.fu"]),
            ..Default::default()
        };
        let (result, recording) = record(ctx, |ctx| ctx.simplify(input, options));
        let result = result?;
        assert_eq!(result, expected);
        let (_, evidence) = recording.certify(ctx, result)?;
        assert_eq!(evidence, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn search_certifies_osr_moves_without_treating_their_citations_as_proofs() {
    with_ctx(|ctx| {
        for (source, target, method, theorem) in [
            (
                "sin(2*x)^2+4*sin(x)^4-4*sin(x)^2",
                "0",
                "trig.matching",
                "OSR.Trigonometry.sinTwoMul_complex",
            ),
            (
                "x*(y+z)",
                "x*y+x*z",
                "rational",
                "OSR.Algebra.distribute_complex",
            ),
        ] {
            let input = parse(ctx, source);
            let expected = parse(ctx, target);
            let options = SimplifyOptions {
                method: methods(&[method]),
                strategy: SimplifyStrategy::Search,
                cost: (method == "rational")
                    .then(|| Cost::measure(move |_, e| Ok(u64::from(e != expected)))),
                ..Default::default()
            };
            let (result, recording) = record(ctx, |ctx| ctx.simplify(input, options));
            let result = result?;
            assert_eq!(result, expected);
            let (mut certificate, level) = recording.certify(ctx, result)?;
            assert_eq!(level, EvidenceLevel::VerinProved);
            assert!(
                certificate.cites.iter().any(|t| &*t.0 == theorem),
                "{:?}",
                certificate.cites
            );
            certificate.cites.push(verin_kernel::RuleTheorem(
                "OSR.Algebra.notInThePinnedPack".into(),
            ));
            assert_eq!(
                verin_checking::check_certificate(ctx, &certificate)?,
                EvidenceLevel::Failed
            );
        }
        Ok(())
    });
}
