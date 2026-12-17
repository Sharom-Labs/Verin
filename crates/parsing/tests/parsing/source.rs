use crate::support::*;

#[test]
fn errors_point_at_the_column_with_a_marker() {
    with_ctx(|ctx| {
        let error = parse_error(ctx, "1 + 2x");
        assert_eq!(
            error.message,
            "implicit multiplication is not supported: write 2*x (column 6)\n    1 + 2x\n         ^"
        );
        let error = parse_error(ctx, "x + y⁺");
        assert!(error.message.contains("(column 6)"), "{}", error.message);
        Ok(())
    });
}
