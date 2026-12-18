use crate::engine::EvidenceLevel;
use crate::support::*;

#[test]
fn a_polynomial_primitive_is_proved() {
    let _test = verin_test_support::start();
    assert_eq!(evidence(&[], "x**2 + 3*x + 1"), EvidenceLevel::VerinProved);
}

#[test]
fn a_cut_guarded_logarithm_is_proved() {
    let _test = verin_test_support::start();
    assert_eq!(evidence(&[], "1/x"), EvidenceLevel::VerinProved);
}

#[test]
fn a_rational_primitive_is_proved() {
    let _test = verin_test_support::start();
    assert_eq!(
        evidence(&[], "(3*x**2 + 1)/(x**3 + x)**2"),
        EvidenceLevel::VerinProved
    );
}

#[test]
#[ignore = "slow: several answers, each differentiated and read exactly"]
fn rational_answers_are_checked() {
    for input in ["1/(x**2 + 1)", "(x**2 - 1)/(x - 1)"] {
        assert_eq!(evidence(&[], input), EvidenceLevel::VerinProved, "{input}");
    }
    let real = &[("x", "Reals")];
    for input in ["1/x", "1/(x**2 - 1)", "1/(x**2 + 1)", "1/(x**3 + 1)"] {
        assert_eq!(
            evidence(real, input),
            EvidenceLevel::NumericallyChecked,
            "{input}"
        );
    }
}

#[test]
#[ignore = "slow: root values and parameters are checked by boxes"]
fn other_answers_are_checked_at_points() {
    assert_eq!(
        evidence(&[], "1/(x**3 + x + 1)"),
        EvidenceLevel::NumericallyChecked
    );
    assert_eq!(evidence(&[], "x**n"), EvidenceLevel::NumericallyChecked);
    assert_eq!(
        evidence(&[], "1/(x**2 + a)"),
        EvidenceLevel::NumericallyChecked
    );
    assert_eq!(
        evidence(&[("x", "Reals"), ("a", "Reals")], "1/(x**2 + a)"),
        EvidenceLevel::NumericallyChecked
    );
}

#[test]
#[ignore = "slow: record integration and differentiation together"]
fn integral_citations_follow_the_answer() {
    use crate::engine::*;
    use verin_checking::{RecordedStep, record};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (input, abs, held) in [
            ("1/x", true, false),
            ("x", false, false),
            ("exp(x**2)", false, true),
        ] {
            let e = parse(ctx, input);
            let (res, rec) = record(ctx, |ctx| {
                let answer = integrate_with(ctx, e, "x", "auto")?;
                if held {
                    ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
                }
                Ok::<_, Error>(())
            });
            res?;
            let names: Vec<_> = rec
                .steps()
                .into_iter()
                .filter_map(|s| match s {
                    RecordedStep::Operation(op) => op.certificate,
                    _ => None,
                })
                .flat_map(|c| c.cites.into_iter().map(|t| t.0))
                .collect();
            let cited = |n: &str| names.iter().any(|s| s == n);
            assert!(cited("Verin.Rules.antiderivativeCertificate"));
            assert_eq!(cited("Verin.Rules.antiderivativeLogAbs"), abs);
            assert_eq!(cited("Verin.Rules.derivativeIntegral"), held);
            for n in names {
                assert!(verin_format::theorems::is_known_theorem(&n));
            }
        }
        Ok(())
    });
}
