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

#[test]
fn printed_operands_keep_their_parentheses_and_parameters() {
    with_ctx(|ctx| {
        let call = |name: &str, arguments: &[Expr]| {
            ctx.construct(ctx.registry().function(name).unwrap(), arguments)
        };
        let code = |e| {
            ctx.to_text(
                e,
                ToTextOptions {
                    form: Some(ToTextForm::Code),
                    ..Default::default()
                },
            )
        };
        let (a, sum) = (parse(ctx, "A"), parse(ctx, "x + 1"));
        let scaled = call("matrix_multiply", &[sum, a])?;
        assert_eq!(text(ctx, scaled), "((x + 1)·A)");
        assert_eq!(code(scaled)?, "((x + 1) * A)");
        let power = call("matrix_power", &[a, sum])?;
        assert_eq!(text(ctx, power), "(A^(x + 1))");
        assert_eq!(code(power)?, "(A**(x + 1))");
        let entry = call("entry", &[a, parse(ctx, "2*n"), parse(ctx, "0")])?;
        assert_eq!(code(entry)?, "A[2*n, 0]");

        // The parameter keeps its name inside the matrix notation.
        let body = call("matrix_multiply", &[ctx.slot(0)?, a])?;
        let map = text(ctx, ctx.lambda(1, body)?);
        assert!(!map.contains('#'), "{map}");
        Ok(())
    });
}
