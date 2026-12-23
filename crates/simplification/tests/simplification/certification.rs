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
fn fu_certifies_double_angles_of_composite_finite_scalars() {
    with_ctx(|ctx| {
        let input = parse(ctx, "2*sin(x*y)*cos(x*y)");
        let expected = parse(ctx, "sin(2*x*y)");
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
fn search_records_a_proved_osr_double_angle() {
    certify_osr_move(
        "sin(2*x)",
        "2*sin(x)*cos(x)",
        "trig.matching",
        "OSR.Trigonometry.sinTwoMul_complex",
    );
}

#[test]
fn search_records_a_proved_osr_distribution() {
    certify_osr_move(
        "x*(y+z)",
        "x*y+x*z",
        "rational",
        "OSR.Algebra.distribute_complex",
    );
}

fn certify_osr_move(source: &str, target: &str, method: &str, theorem: &str) {
    with_ctx(|ctx| {
        let input = parse(ctx, source);
        let expected = parse(ctx, target);
        let options = SimplifyOptions {
            method: methods(&[method]),
            strategy: SimplifyStrategy::Search,
            cost: Some(Cost::measure(move |_, e| Ok(u64::from(e != expected)))),
            ..Default::default()
        };
        let (result, recording) = record(ctx, |ctx| ctx.simplify(input, options));
        let result = result?;
        assert_eq!(result, expected);
        let (mut certificate, level) = recording.certify(ctx, result)?;
        assert_eq!(level, EvidenceLevel::VerinProved);
        assert_eq!(
            certificate
                .cites
                .iter()
                .map(|t| t.0.as_ref())
                .collect::<Vec<_>>(),
            [theorem]
        );
        certificate.cites.push(verin_kernel::RuleTheorem(
            "OSR.Algebra.notInThePinnedPack".into(),
        ));
        assert_eq!(
            verin_checking::check_certificate(ctx, &certificate)?,
            EvidenceLevel::Failed
        );
        Ok(())
    });
}

// Exact zero must certify for the chosen value, not just for a conjugate
// that happens to satisfy the same rational polynomial.
#[test]
fn rational_angle_cosine_zero_is_proved() {
    assert_algebraic_zero("cos(pi/5) - (1 + sqrt(5))/4");
}

#[test]
fn rational_angle_tangent_zero_is_proved() {
    assert_algebraic_zero("tan(pi/12) - 2 + sqrt(3)");
}

#[test]
fn nested_cube_root_zero_is_proved() {
    assert_algebraic_zero("(7 + 5*sqrt(2))**(1/3) - 1 - sqrt(2)");
}

#[test]
fn nonzero_algebraic_conjugate_is_retained() {
    with_ctx(|ctx| {
        let input = parse(ctx, "tan(5*pi/12) - 2 + sqrt(3)");
        let result = ctx.simplify(input, SimplifyOptions::default())?;
        assert_ne!(result, parse(ctx, "0"));
        Ok(())
    });
}

fn assert_algebraic_zero(input: &str) {
    with_ctx(|ctx| {
        let e = parse(ctx, input);
        let (result, recording) = record(ctx, |ctx| ctx.simplify(e, SimplifyOptions::default()));
        let result = result?;
        assert_eq!(result, parse(ctx, "0"), "{input}: {}", text(ctx, result));
        let (_, evidence) = recording.certify(ctx, result)?;
        assert_eq!(evidence, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn a_rational_coefficient_cancels_a_power_offset() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let input = parse(ctx, "(2/3)**(x-2)*4/9");
        let (result, trace) = record(ctx, |ctx| ctx.simplify(input, SimplifyOptions::default()));
        let result = result?;
        let compact = parse(ctx, "(2/3)**x");
        assert!(
            verin_simplification::size(ctx, result)? <= verin_simplification::size(ctx, compact)?
        );
        assert_eq!(trace.certify(ctx, result)?.1, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn positive_rational_power_offset_cancellation_keeps_the_exponent_pole() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(ctx, "(7/5)**(x/y-1)*7/5");
        let (result, trace) = record(ctx, |ctx| ctx.simplify(input, SimplifyOptions::default()));
        let result = result?;
        let compact = parse(ctx, "(7/5)**(x/y)");
        assert!(
            verin_simplification::size(ctx, result)? <= verin_simplification::size(ctx, compact)?
        );
        assert_eq!(trace.certify(ctx, result)?.1, EvidenceLevel::VerinProved);
        let at = |y| {
            ctx.substitute_exact(
                result,
                &[(parse(ctx, "y"), parse(ctx, y))],
                Default::default(),
            )
        };
        assert_eq!(at("1")?, parse(ctx, "(7/5)**x"));
        assert!(matches!(at("0"), Err(e) if matches!(e.kind, ErrorKind::Undefined { .. })));
        Ok(())
    });
}
