//! A change of wave coordinates may shorten the value, but never the domain.

use crate::support::*;
use verin::{RewritingOperations, SimplificationOperations, SimplifyOptions, SimplifyStrategy};

#[test]
fn exponential_coordinates_cancel_at_a_product_phase_with_a_pole() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes"), ("y", "Complexes")]);
        let input = parse(
            ctx,
            "(exp(2*I*x*y) + exp(-2*I*x*y))/(1+cos(x*y)) - 2*cos(2*x*y)/(1+cos(x*y))",
        );
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            checked: true,
            ..Default::default()
        };
        let output = ctx.simplify(input, options)?;
        let zero = parse(ctx, "0");
        assert_eq!(output, ctx.guarded(zero, &[parse(ctx, "1+cos(x*y) != 0")])?);
        assert!(!verin_checking::exact_simplification(ctx, input, zero)?);
        assert!(verin_checking::exact_simplification(ctx, input, output)?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact certification of multivariate wave quotients and their poles"]
fn angle_quotients_contract_without_filling_constituent_poles() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Complexes"), ("y", "Complexes"), ("z", "Complexes")],
        );
        let zero = parse(ctx, "0");
        let at = [
            (parse(ctx, "x"), zero),
            (parse(ctx, "y"), parse(ctx, "1")),
            (parse(ctx, "z"), parse(ctx, "2")),
        ];
        for (wave, low, sign) in [("cot", "sin", -1), ("coth", "sinh", 1)] {
            let (a, b, c) = (
                format!("{wave}(x)"),
                format!("{wave}(y)"),
                format!("{wave}(z)"),
            );
            let d = format!("({a}*{b}+{a}*{c}+{b}*{c}+({sign}))");
            let input = parse(
                ctx,
                &format!("{a}*{b}*{c}/{d}+({sign})*{a}/{d}+({sign})*{b}/{d}+({sign})*{c}/{d}"),
            );
            let output = ctx.simplify(
                input,
                SimplifyOptions {
                    strategy: SimplifyStrategy::Search,
                    checked: true,
                    ..Default::default()
                },
            )?;
            let expected = ctx.guarded(
                parse(ctx, &format!("{wave}(x+y+z)")),
                &[
                    parse(ctx, &format!("{low}(x)!=0")),
                    parse(ctx, &format!("{low}(y)!=0")),
                    parse(ctx, &format!("{low}(z)!=0")),
                ],
            )?;
            assert_eq!(output, expected, "{}", text(ctx, output));
            assert!(verin_checking::exact_simplification(ctx, input, output)?);
            assert!(
                matches!(ctx.substitute_exact(output, &at, Default::default()), Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
        }
        Ok(())
    });
}

#[test]
fn a_quadratic_coefficient_cancels_exactly_in_exponential_coordinates() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let options = SimplifyOptions {
            method: methods(&["rational"]),
            checked: true,
            ..Default::default()
        };
        let zero = parse(ctx, "0");
        let t = "(exp(I*x)+exp(-I*x))";
        let a = format!("({t}+sqrt(7))");
        let b = format!("({t}-sqrt(7))");
        let d = format!("({t}^2-7)");
        let input = parse(ctx, &format!("1/{a}-1/{b}+2*sqrt(7)/{d}"));
        let expected = ctx.guarded(
            zero,
            &[
                parse(ctx, &format!("{a}!=0")),
                parse(ctx, &format!("{b}!=0")),
                parse(ctx, &format!("{d}!=0")),
            ],
        )?;
        let output = ctx.simplify(input, options)?;
        assert_eq!(output, expected, "{}", text(ctx, output));
        // The same denominators with the wrong sign must not certify zero.
        let different = parse(ctx, &format!("1/{a}-1/{b}-2*sqrt(7)/{d}"));
        assert!(!verin_checking::exact_simplification(
            ctx, different, expected
        )?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercises the public budget on a factored wave coefficient"]
fn a_shared_reciprocal_can_cancel_before_local_angle_rewrites() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("a", "Complexes"),
                ("b", "Complexes"),
                ("x", "Complexes"),
                ("z", "Complexes"),
            ],
        );
        declare(
            ctx,
            &[
                ("f", "Functions(Complexes, ())"),
                ("g", "Functions(Complexes, ())"),
            ],
        );
        let w = "f(x)^2*cos(g(x))*sin(g(x))";
        let input = parse(ctx, &format!("(a*{w}-b*{w})/z-(a-b)*{w}/z"));
        let part = ctx.simplify(
            input,
            SimplifyOptions {
                strategy: SimplifyStrategy::Search,
                budget: Some(verin::Budget::Time(std::time::Duration::from_millis(5))),
                ..Default::default()
            },
        )?;
        let expected = ctx.guarded(parse(ctx, "0"), &[parse(ctx, "z!=0")])?;
        assert_eq!(part, expected, "{}", text(ctx, part));
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact checked cancellation of a shifted half-angle rational expression"]
fn a_shifted_half_angle_residual_keeps_the_poles_of_both_coordinates() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Complexes")]);
        let source = parse(
            ctx,
            "-1/(2+cos(x+pi/3)+sin(x)) + (4/3)*\
             (1+(2/3-sqrt(3)/3+tan(x/2))^2/(8/9+4*sqrt(3)/9))^(-1)*\
             (8/9+4*sqrt(3)/9)^(-1)*(1/2+tan(x/2)^2/2)",
        );
        let zero = parse(ctx, "0");
        let x = parse(ctx, "x");
        let pi_at = [(x, parse(ctx, "pi"))];
        for strategy in [SimplifyStrategy::Passes, SimplifyStrategy::Search] {
            let output = ctx.simplify(
                source,
                SimplifyOptions {
                    strategy,
                    checked: true,
                    ..Default::default()
                },
            )?;
            assert!(verin_checking::exact_simplification(ctx, source, output)?);
            // Substitution need not discharge conditions unchanged at x = 0.
            let finite = ctx.substitute_exact(output, &[(x, zero)], Default::default())?;
            let value = match ctx.view(finite)? {
                verin::NodeView::Guarded { value, .. } => value,
                _ => finite,
            };
            assert_eq!(value, zero);
            assert!(
                matches!(ctx.substitute_exact(output, &pi_at, Default::default()),
                Err(error) if matches!(error.kind, verin::ErrorKind::Undefined { .. }))
            );
            assert!(
                matches!(ctx.view(output)?, verin::NodeView::Guarded { value, .. } if value == zero),
                "{}",
                text(ctx, output)
            );
        }
        assert!(!verin_checking::exact_simplification(ctx, source, zero)?);
        Ok(())
    });
}
