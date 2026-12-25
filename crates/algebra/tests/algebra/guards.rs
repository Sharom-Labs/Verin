use crate::support::*;

#[test]
fn a_denominator_moved_into_a_numerator_stays_excluded() {
    assert_eq!(after("1/(1/(x+1)+1)", cancel), "(x + 1)/(x + 2)  (x ≠ -1)");
    assert_eq!(
        after("1/(1/(x+1)+1)", together),
        "(x + 1)/(x + 2)  (x + 1 ≠ 0)"
    );
}

#[test]
fn nonlinear_cancelled_factors_are_guarded_whole() {
    assert_eq!(after("(x**2+1)*x/(x**2+1)", cancel), "x  (x² + 1 ≠ 0)");
}

#[test]
fn repeated_cancelled_factors_give_one_guard() {
    assert_eq!(
        after("(x**3-3*x**2+3*x-1)/(x**2-2*x+1)", cancel),
        "x - 1  (x ≠ 1)"
    );
}

#[test]
#[ignore = "slow: constructs a 20001-term geometric sum"]
fn cancelling_a_large_geometric_sum_preserves_the_pole() {
    use verin_kernel::{BuiltinFunction, NodeView};
    with_ctx(|ctx| {
        let result = cancel(ctx, parse(ctx, "(x^20001-1)/(x-1)"))?;
        let NodeView::Guarded { value, conditions } = ctx.view(result)? else {
            panic!("missing pole")
        };
        assert_eq!(
            conditions,
            &[ctx.construct_builtin(
                BuiltinFunction::NotEqual,
                &[parse(ctx, "x"), parse(ctx, "1")]
            )?]
        );
        assert!(
            matches!(ctx.view(value)?, NodeView::Call{function,arguments} if function == BuiltinFunction::Add.id() && arguments.len()==20001)
        );
        Ok(())
    });
}
