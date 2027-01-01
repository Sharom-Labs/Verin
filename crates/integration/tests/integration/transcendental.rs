use crate::engine::*;
use crate::support::*;
use verin_checking::{RecordedStep, check_certificate, record};

use EvidenceLevel::{NumericallyChecked, VerinProved};

fn certified(expected: EvidenceLevel, inputs: &[&str]) {
    for &s in inputs {
        with_plain_ctx(|ctx| {
            let e = parse(ctx, s);
            let f = integrate_with(ctx, e, "x", "risch")?;
            assert!(
                ctx.is_complete(f, IsCompleteOptions::default())?,
                "{s}: {}",
                text(ctx, f)
            );
            assert_eq!(f, integrate_with(ctx, e, "x", "auto")?, "{s}");
            Ok(())
        });
        assert_eq!(evidence(&[], s), expected, "{s}: {}", integral(s));
    }
}
#[test]
#[ignore = "slow: differential tower reductions and certificate replay"]
fn tower() {
    certified(
        VerinProved,
        &[
            "exp(x)",
            "x*exp(x)",
            "2*x*exp(x^2)",
            "log(x)/x",
            "log(x^2+1)",
            "log(x)^3",
            "1/(x*log(x))",
            "exp(x)/(1+exp(x))",
            "1/(1+exp(x))",
            "exp(x)/(1+exp(x))^2",
            "(x-1)*exp(x)/x^2",
            "exp(x)^(-2)",
            "(1+exp(x))/(x+exp(x))",
            "1/(x*log(x)^2)",
            "(1-exp(x))/(x+exp(x))^2 + 2*exp(x)/(x+exp(x))^2",
        ],
    );
}
#[test]
#[ignore = "slow: independent negative certificate replay, including tampering"]
fn obstruction_is_not_a_search_failure() {
    for (s, negative) in [
        ("exp(-x^2)", true),
        ("x^2*exp(x^2)", true),
        ("exp(x)/x", true),
        ("exp((x+1)^2)", true),
        ("log(x)/(1+x)", true),
        ("1/(x+exp(x))", true),
        ("1/log(x)", true),
        ("exp(sin(x^2))", false),
        ("exp(sin(x))", false),
    ] {
        with_plain_ctx(|ctx| {
            let e = parse(ctx, s);
            let (res, rec) = record(ctx, |ctx| integrate_with(ctx, e, "x", "risch"));
            assert!(!ctx.is_complete(res?, IsCompleteOptions::default())?, "{s}");
            let mut seen = false;
            for step in rec.steps() {
                if let RecordedStep::Operation(op) = step
                    && let Some(mut cert) = op.certificate
                    && Some(cert.kind) == ctx.registry().certificate_kind("not_elementary")
                {
                    assert_eq!(
                        check_certificate(ctx, &cert)?,
                        EvidenceLevel::Inconclusive,
                        "{s}"
                    );
                    seen = true;
                    cert.payload[0] = parse(ctx, "2*x*exp(x^2)");
                    cert.claim =
                        ctx.construct_builtin(BuiltinFunction::Tuple, &cert.payload[..2])?;
                    assert_eq!(check_certificate(ctx, &cert)?, EvidenceLevel::Failed, "{s}");
                }
            }
            assert_eq!(seen, negative, "{s}");
            Ok(())
        });
    }
}
#[test]
fn incomplete_risch_results_explain_which_obstruction_was_proved() {
    check_risch_attempts(&[
        ("exp(-x^2)", Some("exponential power")),
        ("exp(sin(x^2))", Some("power 1 of an exponential")),
    ]);
}

#[test]
#[ignore = "slow: exact square-free residue and nested RDE obstruction replay"]
fn risch_tower_obstruction_families() {
    check_risch_attempts(&[
        ("exp(1/x)^2/x", Some("exponential power")),
        (
            "(1+x^128*(129*(1+x^2)^2-2*x^2)/(1+x^2)^2)*exp(1/(1+x^2))",
            Some("exponential power"),
        ),
        ("log(x)^2/(x+1)", Some("logarithm power")),
        ("1/(1+log(x)^2)", Some("normal-pole residue")),
        ("1/(1+log(x)^13)", Some("normal-pole residue")),
        ("1/(1+exp(x^2)^14)", Some("normal-pole residue")),
        ("1/(1+log(1+exp(x))^13)", Some("normal-pole residue")),
        (
            "((2+exp(x^2))^14+(2+exp(x^2))-28*x*(x+1)*exp(x^2))/(2+exp(x^2))^15",
            Some("normal-pole residue"),
        ),
        ("exp(x)*log(x)", Some("exponential power")),
        ("1/(1+log(x)+exp(log(x)+x)+exp(x))", None),
        (
            "exp(x^3)*(1+exp(x))*(2+exp(x^2))",
            Some("exponential power"),
        ),
        (
            "1/(exp(x^2)+exp(x)+exp(x+x^2))",
            Some("normal-pole residue"),
        ),
        ("log(x)*log(x+1)/x", Some("simple-pole")),
        ("exp(x+1/(1+log(x)))", Some("exponential power")),
        ("exp(1/(1+log(x)))", Some("exponential power")),
        (
            "exp(x+log(1+exp(x))/2+1/(1+log(1+exp(x))))",
            Some("exponential power"),
        ),
        (
            "exp(x^2+log(1+exp(x))+1/(1+log(1+exp(x))))",
            Some("exponential power"),
        ),
        (
            "exp(x+log(1+exp(exp(x)))/2+1/(1+log(1+exp(exp(x)))))/(1+log(1+exp(exp(x))))",
            Some("exponential power"),
        ),
        ("x*exp(exp(x))", Some("exponential power")),
        ("x*exp(exp(exp(x)))", Some("exponential power")),
        ("exp(1/(1+exp(x)))", Some("exponential power")),
        ("x*exp(1/(1+exp(exp(x))))", Some("exponential power")),
        ("x*exp(x+1/(1+exp(exp(x))))", Some("exponential power")),
        ("exp(x+1/(1+exp(x)))/exp(x)", Some("exponential power")),
        ("1/(1+log(1+log(1+exp(x))))", Some("normal-pole residue")),
        ("x*exp(exp(x)+1/(1+exp(x)))", Some("exponential power")),
        (
            "exp((log(x+1)*log(x+2)+1)/log(x+2))/(x+5)",
            Some("exponential power"),
        ),
        ("exp(log(x)^2)", Some("exponential power")),
        ("exp((log(x)^2+1)/log(x))", Some("exponential power")),
        ("1/(1+log(1+exp(x)+exp(x^2)))", Some("normal-pole residue")),
        ("1/(1+log(1+exp(x)))", Some("normal-pole residue")),
        ("log(1+exp(x))^2/(2+exp(x))", Some("limited logarithmic")),
    ]);
}

#[test]
#[ignore = "slow: nested tower reduction and independent derivative checks"]
fn an_exponent_asymptotic_to_a_logarithm_keeps_its_homogeneous_mode() {
    // exp((log(x)^2+1)/log(x)) = x*exp(1/log(x)): the equation for the
    // leading coefficient in log(x) has the rational solution 1/x, so the
    // primitive log(x)/x*exp(..) has a higher degree than the integrand.
    for s in [
        "(1-1/log(x))/x^2*exp((log(x)^2+1)/log(x))",
        "(1-1/log(x+1))/(x+1)^2*exp((log(x+1)^2+1)/log(x+1))",
        "x*(1-1/log(x))*exp((1-2*log(x)^2)/log(x))",
        "(1-2/log(x)^2)/x^3*exp((2*log(x)^3+1)/log(x)^2)",
    ] {
        with_plain_ctx(|ctx| {
            let e = parse(ctx, s);
            let f = integrate_with(ctx, e, "x", "risch")?;
            assert!(
                ctx.is_complete(f, IsCompleteOptions::default())?,
                "{s}: {}",
                text(ctx, f)
            );
            Ok(())
        });
        assert!(evidence(&[], s) <= NumericallyChecked, "{s}");
    }
}

pub(crate) fn check_risch_attempts(examples: &[(&str, Option<&str>)]) {
    for &(input, obstruction) in examples {
        with_plain_ctx(|ctx| {
            let f = integrate_with(ctx, parse(ctx, input), "x", "risch")?;
            let parts = ctx.incomplete_parts(f, Default::default())?;
            assert_eq!(parts.len(), 1, "{input}");
            let attempts = &parts[0].attempts;
            if let Some(obstruction) = obstruction {
                assert_eq!(
                    attempts.len(),
                    1,
                    "{input}: {} {f:?} {parts:?}",
                    text(ctx, f)
                );
                assert_eq!(attempts[0].method, "risch");
                assert_eq!(attempts[0].outcome, "not elementary");
                assert!(
                    attempts[0].reason.contains(obstruction),
                    "{input}: {attempts:?}"
                );
            } else {
                assert!(attempts.is_empty(), "{attempts:?}");
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: polynomial and cyclic Risch equations"]
fn modes() {
    certified(
        VerinProved,
        &[
            "sin(x)",
            "cos(x)",
            "x*cos(3*x)",
            "cos(2*x)*sin(x)",
            "x^3*exp(x/4)*cos(x)",
            "exp(x)*cos(exp(x))",
            "x^10*exp(x)",
            "log(x)^4+log(x)^2+1",
        ],
    );
    certified(
        NumericallyChecked,
        &[
            "sinh(3*x)*cosh(2*x)",
            "sqrt(2)*exp(x)/(1+exp(x))",
            "sqrt(2)*log(x)",
            "(2*x+1)*exp(x)*exp(x^2)",
            "sinh(x)",
            "x^2*exp(x)*sinh(x)",
            "exp(-x)*cosh(x)",
            "x*cosh(2*x)",
        ],
    );
}
#[test]
#[ignore = "slow: Laurent powers"]
fn waves() {
    certified(
        VerinProved,
        &[
            "sin(x)^7*cos(x)^4",
            "tan(x)^7*sec(x)^4",
            "cot(x)^9*csc(x)^3",
            "sin(x)^5*cos(x)^6",
            "(cot(x)^2+1)^3*csc(x)^2*cot(x)^3",
            "(sec(x)^2+tan(x)*sec(x))^2/(sec(x)+tan(x))^2",
            "tan(x)",
            "sin(x)^2",
            "exp(10*x)*sin(exp(x))",
        ],
    );
    certified(NumericallyChecked, &["tanh(x)", "1/cosh(x)"]);
}
#[test]
#[ignore = "slow: pullbacks"]
fn nested() {
    certified(
        VerinProved,
        &[
            "exp(exp(x))*exp(x)",
            "log(log(x))/(x*log(x))",
            "x^3*exp(-x^4)*(1+x^4)^2",
            "exp(cos(x^2))*sin(x^2)*x*(1+cos(x^2))",
            "exp(2*x)/(1+exp(x))",
            "x*sin(x^2)",
            "cos(log(x))/x",
            "exp(x/(x+1))/(x+1)^2",
        ],
    );
    certified(NumericallyChecked, &["exp(sqrt(2)*x)"]);
}

#[test]
#[ignore = "slow: parameter specialization and independent jets"]
fn singular_frequency() {
    for (s, at_zero) in [
        ("exp(a*x)", "x"),
        ("exp(a*x)/(1+exp(a*x))", "x/2"),
        ("1/(1+exp(a*x))", "x/2"),
        ("x*sin(a*x)", "0"),
        ("x^2*cos(a*x)", "x^3/3"),
    ] {
        with_plain_ctx(|ctx| {
            let f = integrate_with(ctx, parse(ctx, s), "x", "risch")?;
            let answer = ctx.substitute(
                f,
                &[(parse(ctx, "a"), parse(ctx, "0"))],
                SubstituteOptions::default(),
            )?;
            assert_eq!(answer, parse(ctx, at_zero), "{s}: {}", text(ctx, answer));
            Ok(())
        });
        assert_eq!(evidence(&[], s), EvidenceLevel::NumericallyChecked, "{s}");
    }
}
#[test]
#[ignore = "slow: rational trig"]
fn rational_waves() {
    for (s, complex, real) in [
        ("1/(1+cos(x))", VerinProved, VerinProved),
        ("1/(2+cos(x))", NumericallyChecked, NumericallyChecked),
        ("1/(cosh(x)+2)", NumericallyChecked, NumericallyChecked),
        (
            "1/(1+exp(sqrt(2)*x))",
            NumericallyChecked,
            NumericallyChecked,
        ),
        ("1/(1+sin(x))", VerinProved, VerinProved),
        ("sin(x)/(1+cos(x)^2)", VerinProved, NumericallyChecked),
        (
            "3/(5+sin(x)+cos(x))",
            NumericallyChecked,
            NumericallyChecked,
        ),
    ] {
        certified(complex, &[s]);
        let v = real_integral(s);
        assert!(!v.contains("integral(") && !v.contains('ⅈ'), "{s}: {v}");
        assert_eq!(evidence(&[("x", "Reals")], s), real, "{s}: {v}");
    }
}

#[test]
fn exponential_method_and_its_rational_base() {
    with_ctx(|ctx| {
        let e = parse(ctx, "x*exp(x)");
        assert_eq!(
            integrate_with(ctx, e, "x", "risch")?,
            parse(ctx, "(x-1)*exp(x)")
        );
        assert!(!ctx.is_complete(
            integrate_with(ctx, e, "x", "hermite")?,
            IsCompleteOptions::default()
        )?);
        assert_eq!(
            integrate_with(ctx, parse(ctx, "(x+1)^2"), "x", "risch")?,
            parse(ctx, "x^3/3+x^2+x")
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: branch and pole checks"]
fn path_guards() {
    assert!(integral("tan(x)").contains("NonpositiveReals"));
    assert!(real_integral("tan(x)").contains("log(|cos(x)|)"));
    assert!(integral("log(x)/x").contains("NonpositiveReals"));
    assert!(!real_integral("log(x)/x").contains("NonpositiveReals"));
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let primitive = integrate_with(ctx, parse(ctx, "1/(2+cos(x))"), "x", "auto")?;
        // The ordinary half-angle formula jumps here, though f is regular.
        let value = ctx.substitute(
            primitive,
            &[(x, parse(ctx, "pi"))],
            SubstituteOptions::default(),
        )?;
        assert_eq!(value, parse(ctx, "pi/sqrt(3)"), "{}", text(ctx, value));
        Ok(())
    });
}

#[test]
#[ignore = "slow: rationalization and independent derivative checks"]
fn linear_radicals_with_parameters_and_products_of_two_have_checked_primitives() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("a", "Reals"),
                ("b", "Reals"),
                ("c", "Reals"),
                ("d", "Reals"),
            ],
        );
        let x = parse(ctx, "x");
        for source in [
            // A chart whose determinant may vanish: `d = 0` is a branch.
            "sqrt(c+d*x)/(a+b*x)",
            "1/((a+b*x)*sqrt(c+d*x))",
            // Two square roots of linear functions merged into one.
            "1/(sqrt(1-2*x)*(3*x+2)*sqrt(5*x+3))",
            "1/(sqrt(a+3*x)*sqrt(b+2*x))",
            "1/(sqrt(a+b*x)*sqrt(c+d*x))",
        ] {
            let input = parse(ctx, source);
            let primitive = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{source}: {}",
                text(ctx, primitive)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(primitive)
                )? <= EvidenceLevel::NumericallyChecked,
                "{source}: {}",
                text(ctx, primitive)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: scaled coordinates, case splits, and independent derivative checks"]
fn binomial_denominators_with_parameters_have_checked_primitives() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        let mut declared = vec![("x", "Reals")];
        declared.extend(["a", "b", "c", "d", "u", "v"].map(|p| (p, "Reals")));
        declare(ctx, &declared);
        let x = parse(ctx, "x");
        for (source, method) in [
            // A denominator over ℚ: linear in the numerator's coefficients.
            ("(u + v*x)/(x^3 + 1)", "auto"),
            ("(u + v*x)/(x^4 + 4)", "auto"),
            // `xⁿ + c` scaled by `ρ = |c|^(1/n)`, split on the sign of `c`.
            ("1/(a + b*x^3)", "auto"),
            ("x^7/(a + b*x^3)", "auto"),
            ("1/(a + c*x^4)", "auto"),
            ("(u + v*x)/(a + b*x^3)^2", "auto"),
            // Two binomials, separated by partial fractions first.
            ("1/((a + b*x^3)*(c + d*x^3))", "auto"),
            // The same after a radical chart, inside Rubi's residuals too.
            ("x^(5/3)/(a + b*x)", "auto"),
            ("x^(5/3)/(a + b*x)", "rubi"),
            // Proportional radicands: one radical of `c + d x`.
            ("1/((c + d*x)^(3/2)*(b*c + b*d*x)^(5/2))", "auto"),
            ("1/(sqrt(c + d*x)*(b*c + b*d*x)^(1/3))", "auto"),
            // `auto` falls back to Rubi when its rational answer is partial.
            ("(a + b*x)*(u + v*x)/x^4", "auto"),
        ] {
            let input = parse(ctx, source);
            let primitive = integrate_with(ctx, input, "x", method)?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{source} ({method}): {}",
                text(ctx, primitive)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(primitive)
                )? <= EvidenceLevel::NumericallyChecked,
                "{source} ({method}): {}",
                text(ctx, primitive)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: rationalization and independent derivative checks"]
fn rationalized_real_radicals_have_checked_primitives() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        for source in [
            "(5*x^3+4)/sqrt(2+3*x)",
            "sqrt(x+sqrt(x))",
            "(2*x+3+sqrt(4*x+5))^(3/2)",
            "1/(x+sqrt(x+1))",
            "sqrt((x+1)/(x+2))/x",
            "sqrt((a-x)/(a+x))/x",
        ] {
            let input = parse(ctx, source);
            let primitive = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{source}: {}",
                text(ctx, primitive)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(primitive)
                )? <= EvidenceLevel::NumericallyChecked,
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generic conic coefficient and discriminant cases"]
fn quadratic_half_powers_reduce_even_and_odd_parts() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("a", "Reals"),
                ("b", "Reals"),
                ("c", "Reals"),
                ("d", "Reals"),
                ("e", "Reals"),
            ],
        );
        for f in [
            "1/(a*x^2+b*x+c)^(5/2)",
            "(d+e*x)/sqrt(a+b*x+c*x^2)",
            "1/sqrt(a+b*x+c*x^2)",
            "(x^2+x+1)*sqrt(2*x^2+3)",
        ] {
            let input = parse(ctx, f);
            let primitive = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{f}: {}",
                text(ctx, primitive)
            );
        }
        Ok(())
    });
}

/// Substituting `u = -log(x)` leaves the factor `log(x)`, which is `-u` and
/// not a constant.
#[test]
#[ignore = "slow: several checked integrals"]
fn a_factor_of_the_new_variable_is_no_constant() {
    for input in [
        "exp(-log(x))*log(x)/x",
        "exp(-log(x+1))*log(x+1)/(x+1)",
        "exp(-3*log(x))*log(x)/x",
        "exp(-sin(x))*sin(x)*cos(x)",
        "sin(-log(x))*log(x)/x",
    ] {
        let evidence = evidence(&[], input);
        assert!(
            matches!(evidence, NumericallyChecked | VerinProved),
            "{input}: {evidence:?} {}",
            integral(input)
        );
    }
}
