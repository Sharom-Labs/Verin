use crate::engine::*;

use crate::support::*;

#[test]
fn determinants_are_deferred_in_rust_and_forced_by_observation() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let pending = ctx.determinant(a, DeterminantOptions::default())?;
        assert_eq!(ctx.node_kind(pending)?, NodeKind::Pending);
        assert_eq!(text(ctx, ctx.force(pending)?), "-2");
        Ok(())
    });
}

#[test]
fn numeric_and_symbolic_determinants() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["1/2", "1/3"], &["1/4", "1/5"]]);
        assert_eq!(text(ctx, determinant(ctx, a)?), "1/60");
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(text(ctx, determinant(ctx, s)?), "-b·c + a·d");
        let complex = matrix(ctx, &[&["1/2 + I", "2"], &["3", "4*I"]]);
        assert_eq!(text(ctx, determinant(ctx, complex)?), "2·ⅈ - 10");
        Ok(())
    });
}

#[test]
fn non_square_matrices_have_no_determinant() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2]]);
        assert_eq!(
            kind(determinant(ctx, a).unwrap_err()),
            ErrorKind::ShapeMismatch
        );
        Ok(())
    });
}
