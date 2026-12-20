use crate::support::*;

#[test]
fn powers_of_sums_multiply_out() {
    assert_eq!(after("(x+1)**3", expand), "x³ + 3·x² + 3·x + 1");
    assert_eq!(
        after("(x+y+1)**2", expand),
        "2·x·y + x² + y² + 2·x + 2·y + 1"
    );
}

#[test]
fn products_distribute() {
    assert_eq!(after("(x+1)*(x-1)", expand), "x² - 1");
    assert_eq!(after("2*(x+y)", expand), "2·x + 2·y");
}

#[test]
fn definedness_lost_while_multiplying_out_becomes_a_guard() {
    assert_eq!(after("x*(1/x + 1)", expand), "x + 1  (x ≠ 0)");
}

#[test]
fn input_guards_are_kept() {
    with_ctx(|ctx| {
        let e = parse(ctx, "(x/x)*(y+1)**2");
        assert_eq!(text(ctx, expand(ctx, e)?), "y² + 2·y + 1  (x ≠ 0)");
        let expanded = parse(ctx, "(x/x)*(y^2 + 2*y + 1)");
        assert_eq!(expand(ctx, expanded)?, expanded);
        Ok(())
    });
}

#[test]
fn function_arguments_expand_inside() {
    assert_eq!(after("sin(x*(x+1))", expand), "sin(x² + x)");
    assert_eq!(after("(sin(x)+1)**2", expand), "2·sin(x) + sin(x)² + 1");
}

#[test]
fn negative_powers_keep_an_expanded_denominator() {
    assert_eq!(after("(x+1)**-2", expand), "1/(x² + 2·x + 1)");
    assert_eq!(
        after("(x+1)**2/(y+1)", expand),
        "x²/(y + 1) + 2·x/(y + 1) + 1/(y + 1)"
    );
}

#[test]
fn rational_powers_combine_through_construction() {
    assert_eq!(after("(x**(1/2)+1)**2", expand), "x + 2·√x + 1");
}

#[test]
fn numbers_and_symbols_are_already_expanded() {
    assert_eq!(after("7", expand), "7");
    assert_eq!(after("x", expand), "x");
}

#[test]
fn expand_collects_coefficients_beyond_the_construction_budget() {
    use verin_kernel::Integer;

    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let large = Integer::ONE.shift_left(10_001);
        let p = ctx.multiply(ctx.integer(large.clone())?, x)?;
        let q = ctx.multiply(ctx.integer(Integer::ONE.subtract(&large))?, x)?;
        assert_eq!(expand(ctx, ctx.add(p, q)?)?, x);
        Ok(())
    });
}
