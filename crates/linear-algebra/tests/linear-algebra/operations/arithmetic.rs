use crate::engine::*;

use crate::support::*;

#[test]
fn products_and_sums() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let b = matrix(ctx, &[&["x"], &["y"]]);
        assert_eq!(
            text(ctx, product(ctx, a, b)?),
            "matrix((x + 2·y,), (3·x + 4·y,))"
        );
        let sum = ctx.matrix_add(a, a, MatrixAddOptions::default())?;
        assert_eq!(text(ctx, sum), "matrix((2, 4), (6, 8))");
        Ok(())
    });
}

#[test]
fn scalars_multiply_every_entry() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2]]);
        let x = parse(ctx, "x");
        assert_eq!(text(ctx, product(ctx, x, a)?), "matrix((x, 2·x))");
        Ok(())
    });
}

#[test]
fn shapes_must_fit() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2]]);
        assert_eq!(
            kind(product(ctx, a, a).unwrap_err()),
            ErrorKind::ShapeMismatch
        );
        let b = integers(ctx, &[&[1], &[2]]);
        let error = ctx
            .matrix_add(a, b, MatrixAddOptions::default())
            .unwrap_err();
        assert_eq!(error.kind, ErrorKind::ShapeMismatch);
        Ok(())
    });
}

#[test]
fn trace_sums_the_diagonal() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(text(ctx, ctx.trace(m, TraceOptions::default())?), "a + d");
        Ok(())
    });
}
