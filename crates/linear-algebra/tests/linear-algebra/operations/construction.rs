use crate::engine::*;

use crate::support::*;

#[test]
fn identity_and_zero_matrices() {
    with_ctx(|ctx| {
        let identity =
            ctx.identity_matrix(&Integer::from_i64(2), IdentityMatrixOptions::default())?;
        assert_eq!(text(ctx, identity), "matrix((1, 0), (0, 1))");
        let zeros = ctx.zero_matrix(
            &Integer::from_i64(1),
            &Integer::from_i64(3),
            ZeroMatrixOptions::default(),
        )?;
        assert_eq!(text(ctx, zeros), "matrix((0, 0, 0))");
        Ok(())
    });
}

#[test]
fn entries_count_from_zero_and_out_of_range_raises() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["1", "2"], &["3", "x"]]);
        let entry = ctx.entry(
            m,
            &Integer::from_i64(1),
            &Integer::from_i64(1),
            EntryOptions::default(),
        )?;
        assert_eq!(text(ctx, entry), "x");
        let error = ctx
            .entry(
                m,
                &Integer::from_i64(2),
                &Integer::ZERO,
                EntryOptions::default(),
            )
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn transpose_exchanges_rows_and_columns() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["1", "2", "3"]]);
        let t = ctx.transpose(m, TransposeOptions::default())?;
        assert_eq!(text(ctx, t), "matrix((1,), (2,), (3,))");
        Ok(())
    });
}

#[test]
fn non_matrices_are_refused_with_a_hint() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let error = ctx.transpose(x, TransposeOptions::default()).unwrap_err();
        assert!(error.message.contains("Matrix([[1, 2], [3, 4]])"));
        Ok(())
    });
}
