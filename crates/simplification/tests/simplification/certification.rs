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

/// Cancel periodic exponential factors on the selected branch only. The
/// argument's cancellation must not create a value at its original pole.
#[test]
fn ordered_piecewise_simplifies_an_integer_phase_without_hoisting_its_pole() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("n", "Integers"),
                ("a", "Integers"),
                ("b", "Integers"),
                ("x", "Reals"),
            ],
        );
        let input = parse(
            ctx,
            "piecewise(exp(n*(2*pi*I*a/n+2*pi*I*b/n)), x>0, 3, true)",
        );
        let options = SimplifyOptions {
            checked: true,
            ..Default::default()
        };
        let (output, recording) = record(ctx, |ctx| ctx.simplify(input, options));
        let output = output?;
        assert!(verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?);
        let (_, evidence) = recording.certify(ctx, output)?;
        assert_eq!(evidence, EvidenceLevel::VerinProved);
        let at = |n, x| {
            ctx.substitute_exact(
                output,
                &[
                    (parse(ctx, "n"), parse(ctx, n)),
                    (parse(ctx, "x"), parse(ctx, x)),
                ],
                Default::default(),
            )
        };
        assert_eq!(at("0", "-1")?, parse(ctx, "3"));
        assert_eq!(at("3", "1")?, parse(ctx, "1"));
        assert!(
            matches!(at("0", "1"), Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }))
        );

        // With the real phase variable x=1/2, the same division
        // produces an odd multiple of πi, not a period.
        let nonperiodic = parse(ctx, "exp(n*(2*pi*I*x/n+2*pi*I*b/n))");
        let claimed = ctx.guarded(parse(ctx, "1"), &[parse(ctx, "n != 0")])?;
        assert!(!verin_checking::exact_simplification(
            ctx,
            nonperiodic,
            claimed
        )?);
        Ok(())
    });
}

/// The geometric sum contracts even when its remaining pole is written
/// using another rational spelling of the exponential's phase.
fn geometric_quotient(phase: &str) {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("n", "Integers"), ("a", "Integers"), ("b", "Integers")],
        );
        let input = parse(
            ctx,
            &format!("piecewise(n, exp({phase})=1, (1-exp(n*({phase})))/(1-exp({phase})), true)/n"),
        );
        let output = ctx.simplify(input, SimplifyOptions::default())?;
        assert!(
            verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?,
            "result: {}",
            text(ctx, output)
        );
        let at_pole = ctx.substitute_exact(
            output,
            &[(parse(ctx, "n"), parse(ctx, "0"))],
            Default::default(),
        );
        assert!(matches!(at_pole, Err(error) if matches!(error.kind, ErrorKind::Undefined { .. })));
        Ok(())
    });
}

#[test]
fn ordered_geometric_quotient_preserves_the_selector_pole() {
    geometric_quotient("2*pi*I*a/n-2*pi*I/n");
}

#[test]
#[ignore = "slow: a phase in three symbols"]
fn ordered_geometric_quotient_of_two_symbols_preserves_the_selector_pole() {
    geometric_quotient("2*pi*I*a/n-2*pi*I*b/n");
}

#[test]
fn lifting_a_strict_scalar_into_piecewise_keeps_the_pole_on_both_branches() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("n", "Integers")]);
        let input = parse(ctx, "Piecewise((n, x>0), otherwise=0)/n");
        let (output, recording) =
            record(ctx, |ctx| ctx.simplify(input, SimplifyOptions::default()));
        let output = output?;
        assert!(verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?);
        assert_eq!(
            recording.certify(ctx, output)?.1,
            EvidenceLevel::VerinProved
        );
        let x = parse(ctx, "x");
        let n = parse(ctx, "n");
        let zero = parse(ctx, "0");
        let one = parse(ctx, "1");
        let at = |point, scale| {
            ctx.substitute_exact(output, &[(x, point), (n, scale)], Default::default())
        };
        for (point, value) in [(one, one), (zero, zero)] {
            assert_eq!(at(point, one)?, value);
            assert!(
                matches!(at(point, zero), Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }))
            );
        }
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

/// Clearing the Laurent denominator of an exact square must not select a
/// sign for that denominator or define the result at a former pole.
#[test]
fn principal_square_root_of_laurent_square_keeps_sign_and_poles() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let input = parse(ctx, "sqrt(1/x**4 + 2/x**2/y + 1/y**2)");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["radicals.denest"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert!(verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?);
        let (x, y) = (parse(ctx, "x"), parse(ctx, "y"));
        let (zero, one, negative_half) = (parse(ctx, "0"), parse(ctx, "1"), parse(ctx, "-1/2"));
        let at = |a, b| ctx.substitute_exact(output, &[(x, a), (y, b)], Default::default());
        // The signed square root is 1 + 1 / (-1/2) = -1, not +1.
        assert_eq!(at(one, negative_half)?, one);
        for (a, b) in [(zero, negative_half), (one, zero)] {
            assert!(
                matches!(at(a, b), Err(err) if matches!(err.kind, ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

/// Explicit nonzero guards must remain part of an exact proof, not force
/// replay to fall back to samples even for a small rational square.
fn guarded_square(radicand: &str) {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let input = ctx.guarded(
            parse(ctx, &format!("sqrt({radicand})")),
            &[parse(ctx, "x != 0")],
        )?;
        let (result, trace) = record(ctx, |ctx| {
            ctx.simplify(
                input,
                SimplifyOptions {
                    method: methods(&["radicals.denest"]),
                    checked: true,
                    ..Default::default()
                },
            )
        });
        assert_eq!(trace.certify(ctx, result?)?.1, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn guarded_laurent_square_replays_exactly() {
    guarded_square("1/x**4 + 2/x**3 + 1/x**2");
}

#[test]
#[ignore = "slow: a square of three terms"]
fn guarded_laurent_square_of_three_terms_replays_exactly() {
    guarded_square("1/x**4 + 2/x**3 + 3/x**2 + 2/x + 1");
}

/// Exponential cancellation may shorten the value, but must keep the
/// reciprocal and logarithm restrictions of both original phases.
fn canceled_phases(input: &str, check: impl FnOnce(&Ctx<'_>, Expr, Expr) -> Result<(), Error>) {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(ctx, input);
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            ..Default::default()
        };
        let result = ctx.simplify(input, options)?;
        check(ctx, input, result)
    });
}

fn is_certified_zero(input: &str) {
    canceled_phases(input, |ctx, input, result| {
        let zero = parse(ctx, "0");
        assert!(matches!(ctx.view(result)?, NodeView::Guarded { value, .. } if value == zero));
        assert!(verin_checking::exact_simplification(ctx, input, result)?);
        Ok(())
    });
}

fn is_undefined_where_its_phases_are(input: &str) {
    canceled_phases(input, |ctx, _, result| {
        let (x, y) = (parse(ctx, "x"), parse(ctx, "y"));
        let at = |a, b| {
            ctx.substitute_exact(
                result,
                &[(x, parse(ctx, a)), (y, parse(ctx, b))],
                Default::default(),
            )
        };
        assert_eq!(at("2", "1")?, parse(ctx, "0"));
        for point in [("0", "1"), ("2", "0")] {
            assert!(
                matches!(at(point.0, point.1), Err(e) if matches!(e.kind, ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

const SHORT_RESIDUAL: &str = "exp(x*(1+log(y)/x)) - y*exp(x)";
const SQUARES: &str = "exp(-(x+log(y)/x)^2)-exp(-(x-log(y)/x)^2)/y^4";

#[test]
fn exponential_residual_cancels_with_its_phase_domain() {
    is_certified_zero(SHORT_RESIDUAL);
}

#[test]
fn a_canceled_exponential_residual_is_undefined_where_its_phases_are() {
    is_undefined_where_its_phases_are(SHORT_RESIDUAL);
}

#[test]
#[ignore = "slow: expands squares in both phases"]
fn exponential_residual_of_squares_cancels_with_its_phase_domain() {
    is_certified_zero(SQUARES);
    is_undefined_where_its_phases_are(SQUARES);
}

/// A principal root and its reciprocal in different terms of a phase
/// can cancel without assuming the base is positive or filling its pole.
#[test]
fn exponential_residual_cancels_reciprocal_radical_powers() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(
            ctx,
            "exp(-(sqrt(x)+log(y)/sqrt(x))^2)-exp(-(sqrt(x)-log(y)/sqrt(x))^2)/y^4",
        );
        let result = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                ..Default::default()
            },
        )?;
        let zero = parse(ctx, "0");
        assert!(matches!(ctx.view(result)?, NodeView::Guarded { value, .. } if value == zero));
        assert!(verin_checking::exact_simplification(ctx, input, result)?);
        let (x, y) = (parse(ctx, "x"), parse(ctx, "y"));
        let at = |a, b| {
            ctx.substitute_exact(
                result,
                &[(x, parse(ctx, a)), (y, parse(ctx, b))],
                Default::default(),
            )
        };
        assert_eq!(at("-1", "-1")?, zero);
        for point in [("0", "1"), ("1", "0")] {
            assert!(
                matches!(at(point.0, point.1), Err(err) if matches!(err.kind, ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

/// Collect a shared fractional power without turning unlike exponents
/// into independent atoms. The checked result must be smaller exactly.
#[test]
fn terms_collect_positive_fractional_power_content() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals"), ("y", "Complexes")]);
        let input = parse(ctx, "x^(4/3)+y*x^(1/3)");
        let result = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["terms"]),
                ..Default::default()
            },
        )?;
        assert!(verin_simplification::size(ctx, result)? < verin_simplification::size(ctx, input)?);
        assert!(verin_checking::exact_simplification(ctx, input, result)?);
        Ok(())
    });
}

/// A polynomial part can be separated from a proper fraction without
/// discarding the original affine pole.
#[test]
fn monic_affine_quotient_separates_without_losing_its_pole() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Complexes"),
                ("y", "Complexes"),
                ("z", "Complexes"),
                ("a", "Complexes"),
                ("b", "Complexes"),
            ],
        );
        let input = parse(ctx, "(a*(x+y*z)+y*b)/(x+y*z)");
        let result = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                ..Default::default()
            },
        )?;
        assert!(verin_simplification::size(ctx, result)? < verin_simplification::size(ctx, input)?);
        assert!(verin_checking::exact_simplification(ctx, input, result)?);
        let point = [("x", "-1"), ("y", "1"), ("z", "1"), ("a", "1"), ("b", "1")]
            .map(|(var, value)| (parse(ctx, var), parse(ctx, value)));
        assert!(
            matches!(ctx.substitute_exact(result, &point, Default::default()),
            Err(err) if matches!(err.kind, ErrorKind::Undefined { .. }))
        );
        Ok(())
    });
}
