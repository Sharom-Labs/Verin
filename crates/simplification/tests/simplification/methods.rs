//! What each method simplifies, and what it leaves alone because a fact
//! is missing.
use crate::support::*;
use verin::{RewritingOperations, SimplificationOperations, SimplifyOptions, SimplifyStrategy};

#[test]
fn pythagorean_identities() {
    with_ctx(|ctx| {
        for (input, expected) in [
            ("sin(x)^2 + cos(x)^2", "1"),
            ("3*sin(x)^2 + 3*cos(x)^2 + y", "y + 3"),
        ] {
            let result = ctx.simplify(parse(ctx, input), verin::SimplifyOptions::default())?;
            assert_eq!(text(ctx, result), expected, "{input}");
        }
        Ok(())
    });
}

#[test]
fn squared_linear_circular_coordinates_simplify_without_search() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let options = SimplifyOptions {
            strategy: SimplifyStrategy::Passes,
            method: methods(&["trig.matching"]),
            checked: true,
            ..Default::default()
        };
        let input = parse(
            ctx,
            "sqrt(2*sin(x)^2/3 + (-cos(x)*sqrt(2)/2 + sqrt(6)*sin(x)/6)^2 + (sqrt(6)*sin(x)/6 + cos(x)*sqrt(2)/2)^2)",
        );
        let output = ctx.simplify(input, options.clone())?;
        assert_eq!(output, parse(ctx, "1"));
        // The value at sin(x) = 0 is not an identity when the cross
        // coefficient is nonzero or the waves use different angles.
        for text in [
            "(sin(x)+cos(x))^2+sin(x)^2",
            "(sin(x)+cos(y))^2+(sin(x)-cos(y))^2",
        ] {
            let input = parse(ctx, text);
            assert_eq!(ctx.simplify(input, options.clone())?, input);
        }
        Ok(())
    });
}

#[test]
fn affine_circular_radicands_keep_their_principal_root() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Complexes"), ("f", "Functions(Complexes, ())")],
        );
        let input = parse(ctx, "sqrt((3+cos(f(x)))^2+sin(f(x))^2)");
        let expected = parse(ctx, "sqrt(10+6*cos(f(x)))");
        let options = SimplifyOptions {
            method: methods(&["trig.matching"]),
            checked: true,
            ..Default::default()
        };
        assert_eq!(ctx.simplify(input, options)?, expected);
        Ok(())
    });
}

#[test]
fn contracting_squared_waves_does_not_fill_a_pole_of_the_phase() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Complexes"), ("f", "Functions(Complexes, ())")],
        );
        let input = parse(
            ctx,
            "(cos(f(1/x))+sin(f(1/x)))^2+(cos(f(1/x))-sin(f(1/x)))^2",
        );
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["trig.matching"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert_ne!(
            output,
            parse(ctx, "2"),
            "a constant alone drops the pole at x=0"
        );
        Ok(())
    });
}

#[test]
fn rearranged_and_hyperbolic_pythagorean_identities() {
    with_ctx(|ctx| {
        for (input, expected) in [("1 - sin(x)^2", "cos(x)²"), ("cosh(x)^2 - sinh(x)^2", "1")] {
            let result = ctx.simplify(parse(ctx, input), verin::SimplifyOptions::default())?;
            assert_eq!(text(ctx, result), expected, "{input}");
        }
        Ok(())
    });
}

#[test]
fn conjugate_wave_binomials_contract_without_expanding_other_factors() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        for (input, expected) in [
            ("y*(cos(x)-1)*(cos(x)+1)", "-y*sin(x)^2"),
            ("y*(sin(x)-1)*(sin(x)+1)", "-y*cos(x)^2"),
            ("y*(cosh(x)-1)*(cosh(x)+1)", "y*sinh(x)^2"),
        ] {
            let output = ctx.simplify(
                parse(ctx, input),
                SimplifyOptions {
                    method: methods(&["trig.matching"]),
                    checked: true,
                    ..Default::default()
                },
            )?;
            assert_eq!(
                output,
                parse(ctx, expected),
                "{input}: {}",
                text(ctx, output)
            );
        }
        Ok(())
    });
}

#[test]
fn double_angles_and_tangent() {
    assert_eq!(simplified(&[], "2*sin(x)*cos(x)"), "sin(2·x)");
    assert_eq!(simplified(&[], "cos(x)^2 - sin(x)^2"), "cos(2·x)");
    assert_eq!(simplified(&[], "sin(x)/cos(x)"), "tan(x)");
}

#[test]
fn double_angle_factors_cancel_inside_sums_without_erasing_their_poles() {
    with_ctx(|ctx| {
        let input = parse(
            ctx,
            "sin(2*(x+1))/(sin(x+1)*cos(x+1)) + sinh(2*(y-2))/(sinh(y-2)*cosh(y-2))",
        );
        let guards = ["sin(x+1)", "cos(x+1)", "sinh(y-2)", "cosh(y-2)"]
            .map(|pole| {
                ctx.construct_builtin(
                    verin::BuiltinFunction::NotEqual,
                    &[parse(ctx, pole), parse(ctx, "0")],
                )
            })
            .into_iter()
            .collect::<Result<Vec<_>, _>>()?;
        let expected = ctx.guarded(parse(ctx, "4"), &guards)?;
        for strategy in [SimplifyStrategy::Passes, SimplifyStrategy::Search] {
            let options = SimplifyOptions {
                strategy,
                checked: true,
                ..Default::default()
            };
            assert_eq!(ctx.simplify(input, options)?, expected);
        }
        Ok(())
    });
}

#[test]
fn cubic_products_collect_in_double_angle_coordinates() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["trig.matching"]),
            ..Default::default()
        };
        for (source, expected) in [
            (
                "-sin(x)^3*cos(x)/4+cos(x)^3*sin(x)/4-sin(2*x)*cos(2*x)/8",
                "0",
            ),
            ("-sin(x)^3*cos(x)+cos(x)^3*sin(x)", "sin(4*x)/4"),
        ] {
            assert_eq!(
                ctx.simplify(parse(ctx, source), options.clone())?,
                parse(ctx, expected),
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
fn tangent_square_contractions_keep_the_cosine_poles() {
    with_ctx(|ctx| {
        let cosine = parse(ctx, "cos(x)");
        let zero = parse(ctx, "0");
        let nonzero = ctx.construct_builtin(verin::BuiltinFunction::NotEqual, &[cosine, zero])?;
        for (input, value, guarded) in [
            ("1/cos(x)^2 - tan(x)^2", "1", true),
            ("a/cos(x)^2 - a*tan(x)^2 + b", "a+b", true),
            ("a + a*tan(x)^2 + b", "a/cos(x)^2 + b", false),
            ("1/cos(y)^2 - tan(x)^2", "1/cos(y)^2 - tan(x)^2", false),
        ] {
            let expected = parse(ctx, value);
            let expected = if guarded {
                ctx.guarded(expected, &[nonzero])?
            } else {
                expected
            };
            let options = SimplifyOptions {
                method: methods(&["trig.matching"]),
                ..Default::default()
            };
            let result = ctx.simplify(parse(ctx, input), options)?;
            assert_eq!(result, expected, "{input}: {}", text(ctx, result));
        }
        Ok(())
    });
}

#[test]
fn exponentials_and_logarithms() {
    assert_eq!(simplified(&[], "exp(x)*exp(y)"), "exp(x + y)");
    assert_eq!(
        simplified(&[("p", "PositiveReals")], "log(p) + log(y)"),
        "log(p·y)"
    );
    // Complex arguments: log(x) + log(y) ≠ log(x·y) at x = y = -1.
    assert_eq!(simplified(&[], "log(x) + log(y)"), "log(x) + log(y)");
    assert_eq!(simplified(&[], "exp(2*log(x))"), "x²  (x ≠ 0)");
    assert_eq!(
        simplified(&[("p", "PositiveReals")], "exp(a*log(p))"),
        "p^a"
    );
}

#[test]
fn logarithm_differences_only_move_positive_real_divisors() {
    with_ctx(|ctx| {
        declare(ctx, &[("p", "PositiveReals")]);
        for (input, expected) in [
            ("log(2*x)-log(2)", "log(x)"),
            ("3*log(p*x)-3*log(p)+y", "3*log(x)+y"),
            ("log(-2*x)-log(-2)", "log(-2*x)-log(-2)"),
            ("log(p*x)-log(x)", "log(p*x)-log(x)"),
        ] {
            let options = SimplifyOptions {
                method: methods(&["logs"]),
                ..Default::default()
            };
            assert_eq!(
                ctx.simplify(parse(ctx, input), options)?,
                parse(ctx, expected),
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
fn hyperbolic_sum_and_difference_change_to_product_coordinates() {
    assert_checked_hyperbolic(&[
        ("sinh(x+y)+sinh(x-y)", "2*sinh(x)*cosh(y)"),
        ("sinh(x+y)-sinh(x-y)", "2*cosh(x)*sinh(y)"),
        ("cosh(x+y)+cosh(x-y)", "2*cosh(x)*cosh(y)"),
        ("cosh(x+y)-cosh(x-y)", "2*sinh(x)*sinh(y)"),
    ]);
}

#[test]
fn hyperbolic_products_contract_to_one_sum_or_difference_angle() {
    assert_checked_hyperbolic(&[
        ("cosh(x+y)*cosh(x-y)-sinh(x+y)*sinh(x-y)", "cosh(2*y)"),
        ("cosh(x+y)*cosh(x-y)+sinh(x+y)*sinh(x-y)", "cosh(2*x)"),
    ]);
}

fn assert_checked_hyperbolic(cases: &[(&str, &str)]) {
    with_ctx(|ctx| {
        for &(input, expected) in cases {
            let options = SimplifyOptions {
                method: methods(&["trig"]),
                checked: true,
                ..Default::default()
            };
            let result = ctx.simplify(parse(ctx, input), options)?;
            assert_eq!(
                result,
                parse(ctx, expected),
                "{input}: {}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

fn assert_hyperbolic_tangent_addition(input: &str, value: &str, center: &str) {
    with_ctx(|ctx| {
        let expected = ctx.guarded(
            parse(ctx, value),
            &[
                parse(ctx, "cosh(x) != 0"),
                parse(ctx, "cosh(y) != 0"),
                parse(ctx, &format!("cosh({center}) != 0")),
            ],
        )?;
        let options = SimplifyOptions {
            method: methods(&["trig"]),
            checked: true,
            ..Default::default()
        };
        let result = ctx.simplify(parse(ctx, input), options)?;
        assert_eq!(result, expected, "{input}: {}", text(ctx, result));
        Ok(())
    });
}

#[test]
fn hyperbolic_tangent_addition_coordinates_keep_constituent_poles() {
    assert_hyperbolic_tangent_addition(
        "tanh(x+y)-tanh(x)/(1+tanh(x)*tanh(y))",
        "cosh(x)*sinh(y)/cosh(x+y)",
        "x+y",
    );
}

#[test]
#[ignore = "slow: exact domain comparison for scaled quotient and signed addition forms"]
fn scaled_and_signed_hyperbolic_tangent_addition_keeps_poles() {
    assert_hyperbolic_tangent_addition(
        "2*tanh(x)/(1+tanh(x)*tanh(y))+2*tanh(y)/(1+tanh(x)*tanh(y))",
        "2*tanh(x+y)",
        "x+y",
    );
    assert_hyperbolic_tangent_addition(
        "tanh(x-y)-tanh(x)/(1-tanh(x)*tanh(y))",
        "-cosh(x)*sinh(y)/cosh(x-y)",
        "x-y",
    );
}

#[test]
fn logarithms_contract_a_principal_arccosine_definition() {
    with_ctx(|ctx| {
        let options = || SimplifyOptions {
            method: methods(&["logs"]),
            ..Default::default()
        };
        for (input, expected) in [
            ("pi+2*I*log(-1+I+sqrt(1-2*I))", "2*arccos(1+I)"),
            ("pi/2+I*log(I*x+sqrt(1-x^2))", "arccos(x)"),
            (
                "pi+2*I*log(-1+I+sqrt(1+2*I))",
                "pi+2*I*log(-1+I+sqrt(1+2*I))",
            ),
        ] {
            assert_eq!(
                ctx.simplify(parse(ctx, input), options())?,
                parse(ctx, expected),
                "{input}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: searches the default method portfolio on a nested trigonometric term"]
fn search_simplifies_the_log_of_a_scaled_pythagorean_sum() {
    use std::sync::Arc;
    use verin_execution::{CancelToken, Clock, Limits, Run};
    use verin_kernel::{Error, Settings, Workspace};

    let test = verin_test_support::start();
    let workspace = Workspace::new(verin::registry());
    test.track_engine_memory(workspace.engine_memory());
    // The quota and the expression store must use the same counter.
    let run = Run::new(
        Limits::default(),
        Clock::system(),
        CancelToken::new(),
        workspace.engine_memory().clone(),
        1,
    );
    workspace
        .run(Arc::new(Settings::default()), &run, |ctx| {
            let input = parse(ctx, "log(2*sin(x)^2 + 2*cos(x)^2)");
            let expected = parse(ctx, "log(2)");
            let headroom = 12 * 1024;
            let options = verin_simplification::Options {
                strategy: verin_simplification::Strategy::Search,
                memory_budget: Some(run.engine_memory().current() + headroom),
                ..Default::default()
            };
            let (value, report) = verin_simplification::simplify_with_report(ctx, input, &options)?;
            assert_eq!(value, expected);
            assert!(
                !report.budget_exhausted,
                "the compact result fits in the search budget"
            );
            Ok::<_, Error>(())
        })
        .unwrap();
    drop(workspace);
    test.finish();
}

#[test]
fn powers_only_where_valid() {
    assert_eq!(
        simplified(
            &[("p", "PositiveReals"), ("q", "PositiveReals")],
            "sqrt(p)*sqrt(q)"
        ),
        "√(p·q)"
    );
    assert_eq!(simplified(&[], "sqrt(x)*sqrt(y)"), "√x·√y");
    assert_eq!(simplified(&[("t", "Reals")], "sqrt(t^2)"), "|t|");
    assert_eq!(simplified(&[], "sqrt(z^2)"), "√(z²)");
}

#[test]
fn rational_normalization_keeps_holes() {
    assert_eq!(simplified(&[], "(x^2 - 1)/(x - 1)"), "x + 1  (x ≠ 1)");
    assert_eq!(simplified(&[], "x^2 + 2*x + 1"), "(x + 1)²");
}

#[test]
fn collecting_terms() {
    assert_eq!(simplified(&[], "a*x + b*x + c"), "c + x·(a + b)");
}

/// Square matrix symbols of one size, by name.
fn square_matrices<const N: usize>(ctx: &verin::Ctx<'_>, names: [&str; N]) -> [verin::Expr; N] {
    let two = parse(ctx, "2");
    let shape = ctx
        .construct_builtin(verin::BuiltinFunction::Tuple, &[two, two])
        .unwrap();
    let domain = ctx
        .construct_builtin(verin::BuiltinFunction::Power, &[parse(ctx, "Reals"), shape])
        .unwrap();
    names.map(|name| {
        let options = verin::SymbolOptions {
            domain: Some(domain),
            ..Default::default()
        };
        ctx.symbol(name, options).unwrap()
    })
}

#[test]
fn collecting_terms_keeps_the_order_of_matrix_factors() {
    with_ctx(|ctx| {
        let [a, b, c] = square_matrices(ctx, ["A", "B", "C"]);
        let options = SimplifyOptions {
            method: methods(&["terms"]),
            ..Default::default()
        };
        let add = |p, q| ctx.construct_builtin(verin::BuiltinFunction::Add, &[p, q]);
        let inside = add(b, c)?;
        for (input, expected) in [
            (
                add(ctx.multiply(a, b)?, ctx.multiply(a, c)?)?,
                ctx.multiply(a, inside)?,
            ),
            (
                add(ctx.multiply(b, a)?, ctx.multiply(c, a)?)?,
                ctx.multiply(inside, a)?,
            ),
        ] {
            assert_eq!(ctx.simplify(input, options.clone())?, expected);
        }
        // No side is common to both terms, and 1 is not a matrix.
        for input in [
            add(ctx.multiply(a, b)?, ctx.multiply(c, a)?)?,
            add(ctx.multiply(b, a)?, a)?,
        ] {
            assert_eq!(ctx.simplify(input, options.clone())?, input);
        }
        Ok(())
    });
}

#[test]
fn contracting_conjugates_keeps_the_order_of_matrix_factors() {
    with_ctx(|ctx| {
        let [a, b] = square_matrices(ctx, ["A", "B"]);
        let matrices = ctx.multiply(a, b)?;
        let input = ctx.multiply(parse(ctx, "(cos(x) - 1)*(cos(x) + 1)"), matrices)?;
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["trig.matching"]),
                ..Default::default()
            },
        )?;
        assert_eq!(output, ctx.multiply(parse(ctx, "-sin(x)^2"), matrices)?);
        Ok(())
    });
}

#[test]
fn squares_with_enormous_exponents_are_not_multiplied_out() {
    for exponent in ["1000000000", "4611686018427387904"] {
        with_ctx(|ctx| {
            let input = parse(ctx, &format!("sin(x)^{exponent} + 1"));
            let options = SimplifyOptions {
                method: methods(&["trig.matching"]),
                ..Default::default()
            };
            assert_eq!(ctx.simplify(input, options)?, input);
            Ok(())
        });
    }
}

#[test]
fn collecting_terms_removes_repeated_power_subexpressions_before_shared_coefficients() {
    with_ctx(|ctx| {
        declare(ctx, &[("n", "Integers"), ("m", "Integers")]);
        let input = parse(
            ctx,
            "(2+sqrt(3))^n/2 + sqrt(3)*(2+sqrt(3))^n/3 + sqrt(3)*m/3",
        );
        let factored = parse(ctx, "(1/2+sqrt(3)/3)*(2+sqrt(3))^n + sqrt(3)*m/3");
        let (result, trace) = verin_checking::record(ctx, |ctx| {
            ctx.simplify(
                input,
                SimplifyOptions {
                    method: methods(&["terms"]),
                    checked: true,
                    ..Default::default()
                },
            )
        });
        let output = result?;
        assert!(
            verin_simplification::size(ctx, output)? <= verin_simplification::size(ctx, factored)?
        );
        assert_eq!(
            trace.certify(ctx, output)?.1,
            verin::EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

fn assert_fu(input: &str, expected: &str) {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["trig.fu"]),
            ..Default::default()
        };
        assert_eq!(
            ctx.simplify(parse(ctx, input), options)?,
            parse(ctx, expected)
        );
        Ok(())
    });
}

#[test]
fn fu_contracts_triple_angles() {
    assert_fu("3*sin(x) - 4*sin(x)^3", "sin(3*x)");
}

#[test]
fn fu_chains_can_reduce_quartic_powers() {
    assert_fu("sin(x)^4 - cos(x)^4 + cos(x)^2", "sin(x)^2");
}

#[test]
fn fu_contracts_circular_angle_differences() {
    assert_fu("cos(x)*cos(y) + sin(x)*sin(y)", "cos(x-y)");
}

#[test]
fn fu_leaves_hyperbolic_functions_unchanged() {
    with_ctx(|ctx| {
        let input = parse(ctx, "cosh(x)^2 - sinh(x)^2");
        for strategy in [
            SimplifyStrategy::Passes,
            SimplifyStrategy::Search,
            SimplifyStrategy::Portfolio,
        ] {
            let options = SimplifyOptions {
                method: methods(&["trig.fu"]),
                strategy,
                ..Default::default()
            };
            assert_eq!(ctx.simplify(input, options)?, input, "{strategy:?}");
        }
        Ok(())
    });
}

#[test]
fn fu_contracts_morrie_products_without_introducing_poles() {
    assert_fu("sin(x)*cos(x)*cos(2*x)*cos(4*x)", "sin(8*x)/8");
    assert_fu(
        "cos(1)*cos(2)*cos(4)*cos(8)*cos(16)*cos(32)*cos(64)*cos(128)*cos(256)*cos(512)",
        "sin(1024)/(1024*sin(1))",
    );
    assert_fu("cos(pi/9)*cos(2*pi/9)*cos(4*pi/9)/2", "1/16");
}

#[test]
fn exact_tangent_sums_contract_without_extending_symbolic_domains() {
    assert_fu(
        "tan(7*pi/18) + tan(5*pi/18) - sqrt(3)*tan(7*pi/18)*tan(5*pi/18)",
        "-sqrt(3)",
    );
}

#[test]
fn exact_tangent_sums_of_fifths_and_fifteenths_contract() {
    assert_fu(
        "tan(pi/5) + tan(2*pi/15) + sqrt(3)*tan(pi/5)*tan(2*pi/15)",
        "sqrt(3)",
    );
}

#[test]
fn a_conjugate_product_root_is_the_magnitude_not_the_argument() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["components"]),
            ..Default::default()
        };
        let input = parse(ctx, "sqrt(z*conjugate(z))");
        let result = ctx.simplify(input, options.clone())?;
        assert_eq!(result, parse(ctx, "abs(z)"));
        assert!(verin_simplification::size(ctx, result)? < verin_simplification::size(ctx, input)?);
        let mismatch = parse(ctx, "sqrt(z*conjugate(w))");
        assert_eq!(ctx.simplify(mismatch, options)?, mismatch);
        Ok(())
    });
}

#[test]
fn piecewise_zips_only_the_same_ordered_partition() {
    with_ctx(|ctx| {
        let a = "Piecewise((x, x > 1), otherwise=3)";
        let b = "Piecewise((3, x > 1), otherwise=2)";
        let input = parse(ctx, &format!("{a} + {b}"));
        let options = SimplifyOptions {
            method: methods(&["piecewise"]),
            strategy: SimplifyStrategy::Portfolio,
            ..Default::default()
        };
        let result = ctx.simplify(input, options.clone())?;
        assert_eq!(result, parse(ctx, "Piecewise((x + 3, x > 1), otherwise=5)"));
        assert!(verin_simplification::size(ctx, result)? < verin_simplification::size(ctx, input)?);
        let mismatched = parse(ctx, &format!("{a} + {}", b.replace("x > 1", "x > 2")));
        assert_eq!(ctx.simplify(mismatched, options)?, mismatched);
        Ok(())
    });
}

#[test]
fn piecewise_retains_the_pole_of_a_test_whose_value_is_known_when_defined() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let zero = parse(ctx, "0");
        let one = parse(ctx, "1");
        for (source, expected) in [
            ("Piecewise((7, abs(1/x) >= 0), otherwise=3)", "7"),
            ("Piecewise((7, abs(1/x) < 0), otherwise=3)", "3"),
            ("Piecewise((7, abs(1/x) >= 0), otherwise=7)", "7"),
        ] {
            let result = ctx.simplify(parse(ctx, source), SimplifyOptions::default())?;
            let at = |value| ctx.substitute_exact(result, &[(x, value)], Default::default());
            assert_eq!(at(one)?, parse(ctx, expected));
            assert!(
                matches!(at(zero), Err(e) if matches!(e.kind, verin::ErrorKind::Undefined { .. })),
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
fn closed_quadratic_radicals_preserve_the_principal_branch_and_decline_unknown_signs() {
    let options = SimplifyOptions {
        method: methods(&["radicals"]),
        ..Default::default()
    };
    assert_eq!(
        simplified_with(&[], "sqrt(3-2*sqrt(2))", options.clone()),
        "√2 - 1"
    );
    assert_eq!(
        simplified_with(&[], "1/(1-sqrt(2))", options.clone()),
        "-√2 - 1"
    );
    assert_eq!(simplified_with(&[], "1/(1+sqrt(x))", options), "1/(√x + 1)");
}

#[test]
fn rational_square_root_residual_keeps_both_denominators() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(
            ctx,
            "1/(x+sqrt(1/(1-y)))-1/(x-sqrt(1/(1-y)))+2*sqrt(1/(1-y))/(x^2-1/(1-y))",
        );
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                checked: true,
                ..Default::default()
            },
        )?;
        let (x, y) = (parse(ctx, "x"), parse(ctx, "y"));
        let (zero, one) = (parse(ctx, "0"), parse(ctx, "1"));
        assert!(
            matches!(ctx.view(output)?, verin::NodeView::Guarded { value, .. } if value == zero)
        );
        assert_eq!(
            ctx.substitute_exact(output, &[(x, zero), (y, zero)], Default::default())?,
            zero
        );
        for poles in [[(x, one), (y, zero)], [(x, zero), (y, one)]] {
            assert!(matches!(
                ctx.substitute_exact(output, &poles, Default::default()),
                Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. })
            ));
        }
        Ok(())
    });
}

#[test]
fn rational_square_root_quotient_preserves_poles_without_adding_conjugate_poles() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(ctx, "1/(sqrt(x^2/y)+(x-x^2/y)/(sqrt(x^2/y)-1))");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert!(verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?);
        let (x, y) = (parse(ctx, "x"), parse(ctx, "y"));
        let at = |a, b| {
            ctx.substitute_exact(
                output,
                &[(x, parse(ctx, a)), (y, parse(ctx, b))],
                Default::default(),
            )
        };
        assert_eq!(at("8", "16")?, parse(ctx, "1/6"));
        // The conjugate of x - sqrt(x²/y) vanishes here, but the source is finite.
        assert_eq!(at("-2", "1")?, parse(ctx, "-1/4"));
        for (a, b) in [("4", "16"), ("2", "1"), ("1", "0")] {
            assert!(
                matches!(at(a, b), Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
fn rational_three_radical_square_denests_only_when_the_coefficients_match() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["radicals"]),
            checked: true,
            ..Default::default()
        };
        let input = parse(
            ctx,
            "sqrt(2 + 6*sqrt(2)/11 + 6*sqrt(11)/11 + 2*sqrt(22)/11)",
        );
        let expected = parse(ctx, "1 + sqrt(1 + 6*sqrt(2)/11)");
        let got = ctx.simplify(input, options.clone())?;
        assert_eq!(got, expected, "{}", text(ctx, got));
        let near_miss = parse(
            ctx,
            "sqrt(3 + 6*sqrt(2)/11 + 6*sqrt(11)/11 + 2*sqrt(22)/11)",
        );
        assert_eq!(ctx.simplify(near_miss, options)?, near_miss);
        Ok(())
    });
}

#[test]
fn sparse_positive_squares_recover_exact_rational_coefficients() {
    with_ctx(|ctx| {
        let cross =
            "2*sqrt(6)/3 + 4*sqrt(10)/3 + 2*sqrt(14) + 4*sqrt(15) + 6*sqrt(21) + 12*sqrt(35)";
        // The square of sqrt(2)/3 + sqrt(3) + 2*sqrt(5) + 3*sqrt(7).
        let input = parse(ctx, &format!("sqrt(776/9 + {cross})"));
        let expected = parse(ctx, "sqrt(2)/3 + sqrt(3) + 2*sqrt(5) + 3*sqrt(7)");
        let near_misses = [
            parse(ctx, &format!("sqrt(777/9 + {cross})")),
            // Same support and diagonal, but one incorrect cross coefficient.
            parse(
                ctx,
                &format!(
                    "sqrt(776/9 + {})",
                    cross.replace("12*sqrt(35)", "13*sqrt(35)")
                ),
            ),
        ];
        let options = SimplifyOptions {
            method: methods(&["radicals"]),
            checked: true,
            ..Default::default()
        };
        assert_eq!(ctx.simplify(input, options.clone())?, expected);
        for miss in near_misses {
            assert_eq!(ctx.simplify(miss, options.clone())?, miss);
        }
        Ok(())
    });
}

#[test]
fn an_expanded_square_with_a_nested_root_keeps_the_principal_branch() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let input = parse(
            ctx,
            "sqrt(10 + sqrt(5) + x^2 + 6*x + 6*sqrt(1+sqrt(5)) + 2*x*sqrt(1+sqrt(5)))",
        );
        let root = parse(ctx, "x+3+sqrt(1+sqrt(5))");
        let expected = parse(ctx, "abs(x+3+sqrt(1+sqrt(5)))");
        let options = SimplifyOptions {
            method: methods(&["radicals"]),
            checked: true,
            ..Default::default()
        };
        let result = ctx.simplify(input, options)?;
        assert_eq!(result, expected, "{}", text(ctx, result));
        assert!(!verin_checking::exact_simplification(ctx, input, root)?);
        Ok(())
    });
}

#[test]
fn an_expanded_multiquadratic_reciprocal_becomes_shorter() {
    with_ctx(|ctx| {
        let input = parse(
            ctx,
            concat!(
                "71/(93 - 61*sqrt(2) - 55*sqrt(3) + 53*sqrt(5) + ",
                "46*sqrt(6) - 34*sqrt(10) - 26*sqrt(15) + 14*sqrt(30))"
            ),
        );
        let expected = parse(ctx, "1 + sqrt(2) + sqrt(3) + sqrt(5)");
        let options = SimplifyOptions {
            method: methods(&["radicals"]),
            checked: true,
            ..Default::default()
        };
        let result = ctx.simplify(input, options)?;
        assert_eq!(result, expected, "{}", text(ctx, result));
        Ok(())
    });
}

#[test]
fn a_positive_multiquadratic_radical_can_factor_inside_the_root() {
    with_ctx(|ctx| {
        let input = parse(ctx, "sqrt(24+12*sqrt(3)+8*sqrt(5)+4*sqrt(15))");
        let options = SimplifyOptions {
            method: methods(&["radicals"]),
            checked: true,
            ..Default::default()
        };
        let result = ctx.simplify(input, options)?;
        // Either partition can carry the common rational factor.
        assert!(
            [
                parse(ctx, "sqrt((2+sqrt(3))*(12+4*sqrt(5)))"),
                parse(ctx, "sqrt((3+sqrt(5))*(8+4*sqrt(3)))"),
            ]
            .contains(&result),
            "{}",
            text(ctx, result)
        );
        Ok(())
    });
}

#[test]
fn kronecker_delta_is_idempotent_but_cannot_drop_a_partial_argument() {
    with_ctx(|ctx| {
        let delta = parse(ctx, "kronecker_delta(x, y)");
        let options = SimplifyOptions {
            method: methods(&["kronecker"]),
            ..Default::default()
        };
        let input = parse(ctx, "kronecker_delta(x, y)^4");
        assert_eq!(ctx.simplify(input, options.clone())?, delta);
        let partial = parse(ctx, "kronecker_delta(1/x, 1/x)");
        assert_eq!(ctx.simplify(partial, options)?, partial);
        Ok(())
    });
}

#[test]
fn gamma_recurrence_keeps_the_nonpositive_integer_poles() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["gamma"]),
            checked: true,
            ..Default::default()
        };
        let input = parse(ctx, "gamma(4/3)/gamma(1/3)");
        assert_eq!(ctx.simplify(input, options.clone())?, parse(ctx, "1/3"));
        let input = parse(ctx, "gamma(x+1)/gamma(x)");
        let expected = ctx.guarded(
            parse(ctx, "x"),
            &[parse(ctx, "not(element(-x,Naturals()))")],
        )?;
        assert_eq!(ctx.simplify(input, options)?, expected);
        assert_eq!(ctx.simplify(input, SimplifyOptions::default())?, expected);
        Ok(())
    });
}

#[test]
fn bessel_reduces_the_even_order_argument_without_a_branch_assumption() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["bessel"]),
            ..Default::default()
        };
        assert_eq!(
            ctx.simplify(parse(ctx, "bessel_j(2,-x)"), options)?,
            parse(ctx, "bessel_j(2,x)")
        );
        Ok(())
    });
}

#[test]
fn checked_sign_and_magnitude_cancel_even_inside_one_summand() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["components"]),
            checked: true,
            ..Default::default()
        };
        for (source, expected) in [
            ("abs(x)*sign(x)", "x"),
            ("abs(x**3+1)*(x**2+sign(x**3+1))", "x**3+1+x**2*abs(x**3+1)"),
            ("abs(x)*(y+sign(z))", "abs(x)*(y+sign(z))"),
        ] {
            assert_eq!(
                ctx.simplify(parse(ctx, source), options.clone())?,
                parse(ctx, expected),
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
fn checked_euler_contractions_below_another_call() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["trig"]),
            checked: true,
            ..Default::default()
        };
        for (source, expected) in [
            ("sin(cos(x)+I*sin(x))", "sin(exp(I*x))"),
            ("sin(cos(x)-I*sin(x))", "sin(exp(-I*x))"),
            ("sin(cosh(x)-sinh(x))", "sin(exp(-x))"),
            ("sin(cos(x)+I*sin(y))", "sin(cos(x)+I*sin(y))"),
        ] {
            assert_eq!(
                ctx.simplify(parse(ctx, source), options.clone())?,
                parse(ctx, expected),
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
fn proportional_positive_binomials_contract_under_a_product_of_square_roots() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["powers"]),
            checked: true,
            ..Default::default()
        };
        let input = parse(ctx, "sqrt(2 + sqrt(5))*sqrt(18 + 9*sqrt(5))");
        let expected = parse(ctx, "3*(2 + sqrt(5))");
        assert_eq!(ctx.simplify(input, options.clone())?, expected);
        let off_ratio = parse(ctx, "sqrt(2 + sqrt(5))*sqrt(18 + 8*sqrt(5))");
        assert_ne!(ctx.simplify(off_ratio, options)?, expected);
        Ok(())
    });
}

#[test]
fn a_factored_closed_radicand_can_denest_without_a_search() {
    with_ctx(|ctx| {
        let input = parse(
            ctx,
            "sqrt(64*sqrt(3) + (1 + sqrt(3))*(36 + 20*sqrt(3)) + 112)",
        );
        let expected = parse(ctx, "10 + 6*sqrt(3)");
        let options = SimplifyOptions {
            checked: true,
            ..Default::default()
        };
        assert_eq!(ctx.simplify(input, options)?, expected);
        Ok(())
    });
}

#[test]
fn mixed_angle_and_exponential_residuals_can_vanish_without_filling_poles() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            checked: true,
            ..Default::default()
        };
        let residual = "exp(I*x) + exp(-I*x) - 2*cos(x)";
        let zero = parse(ctx, "0");
        assert_eq!(ctx.simplify(parse(ctx, residual), options.clone())?, zero);
        let partial = parse(ctx, &format!("({residual})/x + ({residual})"));
        let pole = parse(ctx, "x != 0");
        let expected = ctx.guarded(zero, &[pole])?;
        let answer = ctx.simplify(partial, options)?;
        assert_eq!(answer, expected, "{}", text(ctx, answer));
        Ok(())
    });
}

#[test]
fn exact_closed_surd_arithmetic_uses_the_principal_root() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            checked: true,
            ..Default::default()
        };
        // The conjugate has a negative radical coefficient, but both
        // radicands are positive. Taking the wrong branch gives zero.
        let source = "(9/4+sqrt(5))^(1/2)*(9+4*sqrt(5))^(-1/2) + \
                      (9/4-sqrt(5))^(1/2)*(9-4*sqrt(5))^(-1/2)";
        let answer = ctx.simplify(parse(ctx, source), options)?;
        assert_eq!(answer, parse(ctx, "1"), "{}", text(ctx, answer));
        Ok(())
    });
}

fn check_cubic_compaction(input: &str, index: usize) {
    with_ctx(|ctx| {
        let output = ctx.simplify(
            parse(ctx, input),
            SimplifyOptions {
                strategy: SimplifyStrategy::Search,
                checked: true,
                ..Default::default()
            },
        )?;
        let expected = parse(ctx, &format!("root((t ↦ t^3-3*t-7), {index})"));
        assert_eq!(output, expected, "{}", text(ctx, output));
        Ok(())
    });
}

#[test]
fn search_compacts_closed_real_cubic_radicals() {
    check_cubic_compaction("((7+sqrt(45))/2)^(1/3) + ((7+sqrt(45))/2)^(-1/3)", 0);
}

#[test]
#[ignore = "slow: independently isolates a nonreal conjugate after exact reduction"]
fn search_compacts_closed_complex_cubic_radicals_without_changing_the_conjugate() {
    check_cubic_compaction(
        "((-1+I*sqrt(3))/2)*((7+sqrt(45))/2)^(1/3) + (((-1+I*sqrt(3))/2)*((7+sqrt(45))/2)^(1/3))^(-1)",
        2,
    );
}

#[test]
fn denesting_splits_a_positive_square_over_a_quadratic_field() {
    with_ctx(|ctx| {
        let options = SimplifyOptions {
            checked: true,
            method: methods(&["radicals.denest", "powers.denest"]),
            ..Default::default()
        };
        for (source, expected) in [
            (
                "sqrt(8+5*sqrt(2)+4*sqrt(2+sqrt(2))+2*sqrt(2*(2+sqrt(2))))",
                "2+sqrt(2)+sqrt(2+sqrt(2))",
            ),
            (
                "sqrt(16-2*sqrt(29)+2*sqrt(55-10*sqrt(29)))",
                "sqrt(5)+sqrt(11-2*sqrt(29))",
            ),
        ] {
            let result = ctx.simplify(parse(ctx, source), options.clone())?;
            assert_eq!(
                result,
                parse(ctx, expected),
                "{source}: {}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
fn positive_denominator_stays_inside_the_principal_square_root() {
    with_ctx(|ctx| {
        declare(ctx, &[("a", "NonnegativeReals"), ("b", "PositiveReals")]);
        let input = parse(ctx, "sqrt(a)/sqrt(b)");
        let result = ctx.simplify(
            input,
            SimplifyOptions {
                checked: true,
                strategy: SimplifyStrategy::Search,
                ..Default::default()
            },
        )?;
        assert_eq!(result, parse(ctx, "sqrt(a/b)"), "{}", text(ctx, result));
        Ok(())
    });
}

#[test]
fn a_homogeneous_surd_polynomial_recovers_its_common_rational_factor() {
    use verin::{AlgebraOperations, ExpandOptions};
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let factor = parse(ctx, "2*x^2+3*pi*x-pi^2");
        let rest = parse(
            ctx,
            "x^4+(1+sqrt(2))*x^3*pi+(2-sqrt(2))*x^2*pi^2+x*pi^3+pi^4",
        );
        let expected = ctx.multiply(factor, rest)?;
        // Keep the monic leading term that the recognizer receives from
        // normalized homogeneous expressions.
        let half = parse(ctx, "1/2");
        let expanded = ctx.expand(ctx.multiply(half, expected)?, ExpandOptions::default())?;
        let reduced = ctx.simplify(
            expanded,
            SimplifyOptions {
                checked: true,
                method: methods(&["rational"]),
                ..Default::default()
            },
        )?;
        assert_eq!(
            reduced,
            ctx.multiply(half, expected)?,
            "{}",
            text(ctx, reduced)
        );
        Ok(())
    });
}

#[test]
fn wide_surd_coefficients_share_a_single_denominator() {
    with_ctx(|ctx| {
        let den = "1000000000000000000000000000000";
        let expanded = parse(
            ctx,
            &format!("173/{den}+67*sqrt(2)/{den}+93*sqrt(3)/{den}+129*sqrt(6)/{den}"),
        );
        let result = ctx.simplify(
            expanded,
            SimplifyOptions {
                strategy: SimplifyStrategy::Search,
                checked: true,
                ..Default::default()
            },
        )?;
        // More than one coordinate partition is valid. Require common
        // denominator and exact equality, not a specific radical grouping.
        assert!(
            verin_checking::checkers::exact_simplification(ctx, expanded, result)?,
            "{}",
            text(ctx, result)
        );
        assert_eq!(
            text(ctx, result).matches(den).count(),
            1,
            "{}",
            text(ctx, result)
        );
        Ok(())
    });
}

#[test]
fn affine_square_recovery_preserves_sign_on_both_sides_of_zero() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let input = parse(ctx, "sqrt(9+x^2+4*y^2+6*x+12*y+4*x*y)");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["radicals"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert_ne!(output, input, "the recoverable square should simplify");
        // With y=1 the radicand is (x+5)^2. Check the value rather
        // than requiring a particular spelling of the sign correction.
        for (x, expected) in [
            ("-5-1/1024", "1/1024"),
            ("-5", "0"),
            ("-5+1/1024", "1/1024"),
        ] {
            let at = [
                (parse(ctx, "x"), parse(ctx, x)),
                (parse(ctx, "y"), parse(ctx, "1")),
            ];
            assert_eq!(
                ctx.substitute_exact(output, &at, Default::default())?,
                parse(ctx, expected)
            );
        }
        Ok(())
    });
}

#[test]
fn affine_square_recovery_does_not_turn_the_negative_axis_into_a_magnitude() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Reals")]);
        let input = parse(ctx, "sqrt(9+x^2+4*y^2+6*x+12*y+4*x*y)");
        let at = [
            (parse(ctx, "x"), parse(ctx, "-I")),
            (parse(ctx, "y"), parse(ctx, "-3/2")),
        ];
        // z=-i, so sqrt(z^2)=+i, not z or |z|.
        for checked in [false, true] {
            let output = ctx.simplify(
                input,
                SimplifyOptions {
                    method: methods(&["radicals"]),
                    checked,
                    ..Default::default()
                },
            )?;
            let value = ctx.substitute_exact(output, &at, Default::default())?;
            assert_eq!(
                value,
                parse(ctx, "I"),
                "{} -> {}",
                text(ctx, output),
                text(ctx, value)
            );
        }
        assert!(!verin_checking::exact_simplification(
            ctx,
            input,
            parse(ctx, "abs(3+x+2*y)")
        )?);
        Ok(())
    });
}

#[test]
fn affine_square_recovery_rejects_a_negative_radicand_near_a_real_square() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        // Subtract 1/1048576 from an expanded square; at its zero the
        // principal root is positive imaginary, not zero.
        let input = parse(ctx, "sqrt(9437183/1048576+x^2+4*y^2+6*x+12*y+4*x*y)");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["radicals"]),
                checked: true,
                ..Default::default()
            },
        )?;
        let at = [
            (parse(ctx, "x"), parse(ctx, "-5")),
            (parse(ctx, "y"), parse(ctx, "1")),
        ];
        assert_eq!(
            ctx.substitute_exact(output, &at, Default::default())?,
            parse(ctx, "I/1024")
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified numerical enclosures on both sides of the complex cut"]
fn affine_root_keeps_the_principal_value_on_both_sides_of_the_cut() {
    use verin::{BuiltinFunction, Integer, NodeView, NumericOperations, Rational};

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Reals")]);
        let input = parse(ctx, "sqrt(9+x^2+4*y^2+6*x+12*y+4*x*y)");
        let output = ctx.simplify(input, SimplifyOptions::default())?;
        // At x=i, choose y so z=3+x+2y is ±1/1024+i. The correct
        // roots have the same positive real part and opposite imaginary
        // parts, as follows by squaring and taking the root in Re > 0.
        for (y, negative_root) in [("-3/2-1/2048", "-1/1024+I"), ("-3/2+1/2048", "-1/1024-I")] {
            let at = [
                (parse(ctx, "x"), parse(ctx, "I")),
                (parse(ctx, "y"), parse(ctx, y)),
            ];
            let value = ctx.substitute_exact(output, &at, Default::default())?;
            let error = ctx.add(value, parse(ctx, negative_root))?;
            let distance = ctx.construct_builtin(BuiltinFunction::Magnitude, &[error])?;
            let numeric = ctx.numeric(distance, Default::default())?;
            let enclosure = ctx.enclosure(numeric, Default::default())?;
            let NodeView::Call {
                arguments: [_, upper, ..],
                ..
            } = ctx.view(enclosure)?
            else {
                panic!("expected an interval, got {}", text(ctx, enclosure));
            };
            let upper = match ctx.view(*upper)? {
                NodeView::Integer(n) => Rational::from_integer(n.clone()),
                NodeView::Rational(q) => q.clone(),
                _ => panic!("expected an exact endpoint"),
            };
            assert!(upper < Rational::new(Integer::ONE, Integer::from_i64(4096), ctx.run())?);
        }
        Ok(())
    });
}

#[test]
fn affine_square_does_not_fill_a_reciprocal_pole() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let input = parse(ctx, "sqrt(9+1/x^2+4*y^2+6/x+12*y+4*y/x)");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["radicals"]),
                checked: true,
                ..Default::default()
            },
        )?;
        let at = |x| {
            [
                (parse(ctx, "x"), parse(ctx, x)),
                (parse(ctx, "y"), parse(ctx, "-3/2")),
            ]
        };
        assert_eq!(
            ctx.substitute_exact(output, &at("-2"), Default::default())?,
            parse(ctx, "1/2")
        );
        for expression in [input, output] {
            let result = ctx.substitute_exact(expression, &at("0"), Default::default());
            assert!(
                matches!(result, Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: checked search on the captured mixed radical and cosine square"]
fn captured_radical_and_cosine_square_has_a_positive_root() {
    with_ctx(|ctx| {
        let input = parse(
            ctx,
            concat!(
                "sqrt(2+sqrt(3)+cos(2)^2+cos(3)^2+2*sqrt(1+sqrt(3))+2*cos(2)+2*cos(3)",
                "+2*sqrt(1+sqrt(3))*cos(2)+2*sqrt(1+sqrt(3))*cos(3)+2*cos(2)*cos(3))"
            ),
        );
        // The radicand is the square of this sum; it is positive
        // because each cosine is >= -1 and the inner root is > 1.
        let root = parse(ctx, "1+sqrt(1+sqrt(3))+cos(2)+cos(3)");
        let magnitude = parse(ctx, "abs(1+sqrt(1+sqrt(3))+cos(2)+cos(3))");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                strategy: SimplifyStrategy::Search,
                checked: true,
                ..Default::default()
            },
        )?;
        assert!(
            output == root || output == magnitude,
            "{}",
            text(ctx, output)
        );
        Ok(())
    });
}

#[test]
fn harmonic_rational_arithmetic_keeps_both_harmonic_and_phase_poles() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let input = parse(ctx, "sin(2/x)/sin(1/x)^2 + 4*sin(1/x)^2/sin(2/x)");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                checked: true,
                ..Default::default()
            },
        )?;
        let x = parse(ctx, "x");
        assert!(
            verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?,
            "{}",
            text(ctx, output)
        );
        let at = |v| ctx.substitute_exact(output, &[(x, parse(ctx, v))], Default::default());
        assert_eq!(at("4/pi")?, parse(ctx, "4"));
        for pole in ["0", "2/pi"] {
            assert!(
                matches!(at(pole), Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
fn separated_rational_sum_retains_each_partial_denominator() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(ctx, "(tan(x)+I*tan(x)+tan(y)-I*tan(y))/(tan(x)*tan(y))");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert!(
            verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?,
            "{}",
            text(ctx, output)
        );
        let x = parse(ctx, "x");
        let y = parse(ctx, "y");
        let compact = parse(ctx, "(1+I)/tan(y)+(1-I)/tan(x)");
        assert!(
            verin_simplification::size(ctx, output)? <= verin_simplification::size(ctx, compact)?
        );
        let at = |a, b| {
            ctx.substitute_exact(
                output,
                &[(x, parse(ctx, a)), (y, parse(ctx, b))],
                Default::default(),
            )
        };
        assert_eq!(at("pi/4", "pi/4")?, parse(ctx, "2"));
        for (a, b) in [("0", "pi/4"), ("pi/4", "pi/2")] {
            assert!(
                matches!(at(a, b), Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
fn rational_exponent_cancellation_keeps_the_exponents_pole() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(ctx, "2**(x*(1-(x+y)/x))");
        let output = ctx.simplify(
            input,
            SimplifyOptions {
                method: methods(&["rational"]),
                checked: true,
                ..Default::default()
            },
        )?;
        assert!(
            verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?,
            "{}",
            text(ctx, output)
        );
        let x = parse(ctx, "x");
        let y = parse(ctx, "y");
        let at = |v| {
            ctx.substitute_exact(
                output,
                &[(x, parse(ctx, v)), (y, parse(ctx, "-2"))],
                Default::default(),
            )
        };
        assert_eq!(at("3")?, parse(ctx, "4"));
        assert!(
            matches!(at("0"), Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
        );
        Ok(())
    });
}

/// Positive rational scaling does not choose another principal root, even
/// with a negative or complex radicand. A cancelled pole is still excluded.
#[test]
fn scaled_principal_roots_cancel_without_losing_the_pole() {
    use verin::NumericOperations;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let input = parse(ctx, "2*sqrt(x/2+3/2)/(x-1)-sqrt(2)*sqrt(x+3)/(x-1)");
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            checked: true,
            ..Default::default()
        };
        let (output, recording) = verin_checking::record(ctx, |ctx| ctx.simplify(input, options));
        let output = output?;
        let x = parse(ctx, "x");
        let zero = parse(ctx, "0");
        assert!(
            matches!(ctx.view(output)?, verin::NodeView::Guarded { value, .. } if value == zero)
        );
        let (_, evidence) = recording.certify(ctx, output)?;
        assert_eq!(evidence, verin::EvidenceLevel::VerinProved);
        for point in ["0", "-5"] {
            assert_eq!(
                ctx.substitute_exact(output, &[(x, parse(ctx, point))], Default::default())?,
                zero
            );
        }
        // Exact substitution can retain a ground complex condition. Its
        // numerical evaluation must verify that the condition is true.
        let at_i = ctx.substitute_exact(output, &[(x, parse(ctx, "I"))], Default::default())?;
        let enclose = |e| ctx.enclosure(ctx.numeric(e, Default::default())?, Default::default());
        assert_eq!(enclose(at_i)?, enclose(zero)?);
        assert!(matches!(
            ctx.substitute_exact(output, &[(x, parse(ctx, "1"))], Default::default()),
            Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. })
        ));
        Ok(())
    });
}

#[test]
fn reciprocal_tangents_share_a_phase_without_filling_their_poles() {
    with_ctx(|ctx| {
        declare(ctx, &[("z", "Complexes")]);
        let input = parse(ctx, "(2+I)/tan(z)+(-1+2*I)/tan(I*z)");
        let options = SimplifyOptions {
            method: methods(&["trig.matching"]),
            checked: true,
            ..Default::default()
        };
        let (output, recording) = verin_checking::record(ctx, |ctx| ctx.simplify(input, options));
        let output = output?;
        assert!(verin_simplification::size(ctx, output)? < verin_simplification::size(ctx, input)?);
        assert_eq!(
            recording.certify(ctx, output)?.1,
            verin::EvidenceLevel::VerinProved
        );
        for point in ["0", "pi/2", "I*pi/2"] {
            let at = ctx.substitute_exact(
                output,
                &[(parse(ctx, "z"), parse(ctx, point))],
                Default::default(),
            );
            assert!(
                matches!(at, Err(e) if matches!(e.kind, verin::ErrorKind::Undefined { .. })),
                "{point}"
            );
        }
        Ok(())
    })
}

#[test]
fn simplification_keeps_a_polynomial_with_an_undecided_factorization() {
    use verin::{AlgebraOperations, ErrorKind};

    with_ctx(|ctx| {
        let input = parse(ctx, "x^2000000 + x + 1");
        let error = ctx.factor(input, Default::default()).unwrap_err();
        assert_eq!(error.kind, ErrorKind::SolutionNotFound);
        assert_eq!(ctx.simplify(input, SimplifyOptions::default())?, input);
        Ok(())
    });
}

#[test]
#[ignore = "slow: tries a large geometric sum"]
fn large_rational_proposals_can_decline_without_failing_simplification() {
    with_ctx(|ctx| {
        let geometric = parse(ctx, "(x^20001-1)/(x-1)");
        ctx.simplify(geometric, SimplifyOptions::default())?;
        Ok(())
    });
}
