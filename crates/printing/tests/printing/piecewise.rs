use cedar_kernel::*;

use crate::support::*;

/// `Piecewise((1, x ≠ 0), (x/y  (y ≠ 0), x > 1), otherwise=0)` and the
/// same without the otherwise branch.
fn examples(ctx: &Ctx<'_>) -> (Expr, Expr) {
    let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
    let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
    let truth = call(ctx, BuiltinFunction::True, &[]);
    let greater = call(ctx, BuiltinFunction::Greater, &[x, one]);
    let quotient = divide(ctx, x, y);
    let guarded = ctx.guarded(quotient, &[not_equal(ctx, y, zero)]).unwrap();
    let branches = [one, not_equal(ctx, x, zero), guarded, greater];
    let mut total = branches.to_vec();
    total.extend([zero, truth]);
    (
        call(ctx, BuiltinFunction::Piecewise, &total),
        call(ctx, BuiltinFunction::Piecewise, &branches),
    )
}

#[test]
fn one_line_pairs_with_otherwise_by_keyword() {
    with_ctx(|ctx| {
        let (total, partial) = examples(ctx);
        assert_eq!(
            line(ctx, total),
            "Piecewise((1, x ≠ 0), ((x/y  (y ≠ 0)), x > 1), otherwise=0)"
        );
        assert_eq!(
            line(ctx, partial),
            "Piecewise((1, x ≠ 0), ((x/y  (y ≠ 0)), x > 1))"
        );
        Ok(())
    });
}

#[test]
fn code_is_the_python_constructor() {
    with_ctx(|ctx| {
        let (total, _) = examples(ctx);
        assert_eq!(
            code(ctx, total),
            "Piecewise((1, x.not_equal_to(0)), ((x/y).assume(y.not_equal_to(0)), x.greater_than(1)), otherwise=0)"
        );
        Ok(())
    });
}

#[test]
fn latex_is_a_cases_environment() {
    with_ctx(|ctx| {
        let (total, _) = examples(ctx);
        assert_eq!(
            latex(ctx, total),
            "\\begin{cases} 1 & \\text{if } x \\neq 0 \\\\ \\frac{x}{y} \\quad \\left(y \\neq 0\\right) & \\text{if } x > 1 \\\\ 0 & \\text{otherwise} \\end{cases}"
        );
        Ok(())
    });
}
