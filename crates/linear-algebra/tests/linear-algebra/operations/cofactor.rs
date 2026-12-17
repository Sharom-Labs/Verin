use crate::engine::*;

use crate::support::*;

#[test]
fn cofactors_are_signed_minors() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[2, 4, 6], &[1, 0, 1]]);
        assert_eq!(text(ctx, cofactor(ctx, a, 0, 1)?), "4");
        assert_eq!(text(ctx, cofactor(ctx, a, 2, 2)?), "0");
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(text(ctx, cofactor(ctx, s, 0, 1)?), "-c");
        assert!(matches!(
            kind(cofactor(ctx, s, 2, 0).unwrap_err()),
            ErrorKind::InvalidArgument { .. }
        ));
        Ok(())
    });
}

#[test]
fn adjugates_at_every_rank() {
    with_ctx(|ctx| {
        let full = integers(ctx, &[&[1, 2], &[3, 4]]);
        assert_eq!(text(ctx, adjugate(ctx, full)?), "matrix((4, -2), (-3, 1))");
        assert_eq!(
            text(ctx, cofactor_matrix(ctx, full)?),
            "matrix((4, -3), (-2, 1))"
        );
        // Rank n − 1: Cayley-Hamilton.
        let deficient = integers(ctx, &[&[1, 2, 3], &[2, 4, 6], &[1, 0, 1]]);
        assert_eq!(
            text(ctx, adjugate(ctx, deficient)?),
            "matrix((4, -2, 0), (4, -2, 0), (-4, 2, 0))"
        );
        // Rank below n − 1: zero.
        let ones = integers(ctx, &[&[1, 1, 1], &[1, 1, 1], &[1, 1, 1]]);
        assert_eq!(
            text(ctx, adjugate(ctx, ones)?),
            "matrix((0, 0, 0), (0, 0, 0), (0, 0, 0))"
        );
        Ok(())
    });
}

#[test]
fn symbolic_adjugates_need_no_guard() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(text(ctx, adjugate(ctx, s)?), "matrix((d, -b), (-c, a))");
        let half = matrix(ctx, &[&["x", "1"], &["1/2", "x"]]);
        assert_eq!(
            text(ctx, adjugate(ctx, half)?),
            "matrix((x, -1), (-1/2, x))"
        );
        let outside = matrix(ctx, &[&["sin(x)", "1"], &["1", "cos(x)"]]);
        assert_eq!(
            text(ctx, adjugate(ctx, outside)?),
            "matrix((cos(x), -1), (-1, sin(x)))"
        );
        Ok(())
    });
}
