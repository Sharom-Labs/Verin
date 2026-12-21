use crate::support::*;

#[test]
fn common_factors_cancel_with_a_guard_for_their_zeros() {
    assert_eq!(after("(x**2-1)/(x-1)", cancel), "x + 1  (x ≠ 1)");
}

#[test]
fn factors_still_in_the_denominator_need_no_guard() {
    assert_eq!(after("(x**2-1)/(x**2-2*x+1)", cancel), "(x + 1)/(x - 1)");
}

#[test]
fn rational_coefficients_collect_into_one_constant() {
    assert_eq!(after("(x/2+1/2)/(x/3)", cancel), "3·(x + 1)/(2·x)");
}

#[test]
fn multivariate_common_factors_cancel() {
    assert_eq!(after("(x**2-y**2)/(x-y)", cancel), "x + y  (x - y ≠ 0)");
}

#[test]
fn polynomials_are_returned_expanded() {
    assert_eq!(after("(x+1)**2", cancel), "x² + 2·x + 1");
}

#[test]
fn a_zero_numerator_still_excludes_the_affine_pole() {
    with_ctx(|ctx| {
        let input = parse(ctx, "(4+4*x-2*(2+2*x))/(2+2*x)");
        let expected = ctx.guarded(parse(ctx, "0"), &[parse(ctx, "x != -1")])?;
        assert_eq!(cancel(ctx, input)?, expected);
        Ok(())
    });
}

#[test]
fn a_radical_relation_cancels_the_numerator_without_filling_the_pole() {
    use verin_kernel::ErrorKind;
    with_checked_ctx(|ctx| {
        let x = parse(ctx, "x");
        let zero = parse(ctx, "0");
        let pole = parse(ctx, "sqrt(-1)");
        let input = parse(ctx, "x^2/(x^2+1)^(5/2) + 1/(x^2+1)^(5/2) - 1/(x^2+1)^(3/2)");
        let output = cancel(ctx, input)?;
        let verin_kernel::NodeView::Guarded { value, .. } = ctx.view(output)? else {
            panic!("a zero with the original pole, got {}", text(ctx, output));
        };
        assert_eq!(value, zero);
        let at = |e, point| verin_rewriting::substitute(ctx, e, &[(x, point)]);
        assert_eq!(at(output, parse(ctx, "2"))?, zero);
        assert!(matches!(
            at(output, pole).unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        let near_miss = parse(ctx, "x^2/(x^2+1)^(5/2) + 2/(x^2+1)^(5/2) - 1/(x^2+1)^(3/2)");
        assert_eq!(at(cancel(ctx, near_miss)?, zero)?, parse(ctx, "1"));
        Ok(())
    });
}
