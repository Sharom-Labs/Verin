mod laurent_reference;

use verin_api::*;
use verin_kernel::{ErrorKind, NodeView};

use crate::support::{parse, text, with_checked_ctx};

#[test]
fn partial_fractions_over_q_include_the_polynomial_part_and_each_pole_order() {
    with_checked_ctx(|ctx| {
        let input = parse(
            ctx,
            "(4*x^5+4*x^4+19*x^3+35*x^2+22*x+7)/((2*x+1)^2*(x^2+1))",
        );
        let x = parse(ctx, "x");
        let expected = parse(ctx, "x+1/(2*x+1)+2/(2*x+1)^2+(3*x+4)/(x^2+1)");
        let result = ctx.force(ctx.apart(input, x, ApartOptions::default())?)?;
        assert_eq!(result, expected, "{}", text(ctx, result));
        Ok(())
    });
}

#[test]
fn partial_fractions_keep_cancelled_and_uncancelled_poles() {
    with_checked_ctx(|ctx| {
        let input = parse(ctx, "(x-2)/((x-2)*(x-1))");
        let x = parse(ctx, "x");
        let result = ctx.force(ctx.apart(input, x, ApartOptions::default())?)?;
        assert!(matches!(ctx.view(result)?, NodeView::Guarded { .. }));
        let at = |point| verin_rewriting::substitute(ctx, result, &[(x, parse(ctx, point))]);
        assert_eq!(at("3")?, parse(ctx, "1/2"));
        for point in ["1", "2"] {
            assert!(matches!(
                at(point).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}

#[test]
fn simple_rational_poles_keep_their_residues_and_exclude_a_removed_root() {
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        let input = parse(ctx, "(x^2-1)/((x-1)*(x-3)*(2*x+1)*(x+2))");
        let result = ctx.force(ctx.apart(input, x, ApartOptions::default())?)?;
        let NodeView::Guarded { value, .. } = ctx.view(result)? else {
            panic!(
                "missing guard for the cancelled pole: {}",
                text(ctx, result)
            );
        };
        assert_eq!(
            value,
            parse(ctx, "4/(35*(x-3))-1/(21*(x+1/2))-1/(15*(x+2))")
        );
        let at = |point| verin_rewriting::substitute(ctx, result, &[(x, parse(ctx, point))]);
        assert_eq!(at("0")?, parse(ctx, "-1/6"));
        assert!(matches!(
            at("1").unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}

#[test]
fn equally_spaced_poles_keep_nonmonic_residues_and_cancellation_guards() {
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (input, expected, value_at_zero, cancelled) in [
            (
                "(x^2+x-2)/((x-4)*(2*x+10)*(x-7)*(x-1)*(x+2))",
                "1/(216*(x+5))-1/(54*(x-4))+1/(72*(x-7))",
                "1/280",
                &["1", "-2"][..],
            ),
            (
                "(4*x^2+2*x-2)/((2*x-4)*(4*x+10)*(2*x-7)*(2*x-1)*(2*x+2))",
                "1/(432*(x+5/2))-1/(108*(x-2))+1/(144*(x-7/2))",
                "1/280",
                &["1/2", "-1"][..],
            ),
        ] {
            let result = ctx.force(ctx.apart(parse(ctx, input), x, ApartOptions::default())?)?;
            let NodeView::Guarded { value, .. } = ctx.view(result)? else {
                panic!("missing guard for a cancelled pole: {}", text(ctx, result));
            };
            assert_eq!(value, parse(ctx, expected));
            let at = |point| verin_rewriting::substitute(ctx, result, &[(x, parse(ctx, point))]);
            assert_eq!(at("0")?, parse(ctx, value_at_zero));
            for &point in cancelled {
                assert!(matches!(
                    at(point).unwrap_err().kind,
                    ErrorKind::Undefined { .. }
                ));
            }
        }
        Ok(())
    });
}

#[test]
fn split_repeated_rational_poles_keep_multiplicities_and_the_original_domain() {
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        // The two nonidentical factors at 1 give a triple pole before
        // cancellation. The root 4 disappears entirely from the value.
        let input = parse(
            ctx,
            "((x-1)*(x-4)^2*(x^2+1))/((x-1)^2*(2*x-2)*(x+2)^2*(2*x+1)*(x-4)^2)",
        );
        let expected = parse(
            ctx,
            "1/(27*(x-1)^2)-1/(81*(x-1))-5/(54*(x+2)^2)-4/(81*(x+2))+5/(81*(x+1/2))",
        );
        let result = ctx.force(ctx.apart(input, x, ApartOptions::default())?)?;
        let NodeView::Guarded { value, .. } = ctx.view(result)? else {
            panic!(
                "missing guard for the cancelled pole: {}",
                text(ctx, result)
            );
        };
        assert_eq!(value, expected, "{}", text(ctx, result));
        let at = |point| verin_rewriting::substitute(ctx, result, &[(x, parse(ctx, point))]);
        assert_eq!(at("0")?, parse(ctx, "1/8"));
        for point in ["-2", "-1/2", "1", "4"] {
            assert!(matches!(
                at(point).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}
