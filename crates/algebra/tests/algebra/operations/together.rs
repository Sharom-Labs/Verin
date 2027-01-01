use crate::support::*;

#[test]
fn terms_go_over_the_least_common_denominator() {
    assert_eq!(after("1/x+1/y", together), "(x + y)/(x·y)");
    assert_eq!(after("1/x+1/x**2", together), "(x + 1)/x²");
}

#[test]
fn numeric_denominators_use_their_least_common_multiple() {
    assert_eq!(after("x/2+1/3", together), "(3·x + 2)/6");
    assert_eq!(after("x/4+y/6", together), "(2·y + 3·x)/12");
}

#[test]
fn numerators_are_not_expanded() {
    assert_eq!(after("(x+1)**2/y + 1", together), "(y + (x + 1)²)/y");
}

#[test]
fn expressions_without_denominators_are_unchanged() {
    assert_eq!(after("x+y", together), "x + y");
}

#[test]
fn an_exponent_past_the_machine_range_is_refused() {
    with_ctx(|ctx| {
        // The denominator is x^(27·10^18), and 27·10^18 > 2^64.
        let e = parse(ctx, "((x**-3000000000 + 1)**3000000000 + 1)**3");
        assert!(together(ctx, e).is_err());
        // Without the last power everything still fits.
        let e = parse(ctx, "(x**-3000000000 + 1)**3000000000");
        assert_eq!(
            together(ctx, e)?,
            parse(
                ctx,
                "(x**3000000000 + 1)**3000000000/x**9000000000000000000"
            ),
        );
        Ok(())
    });
}
