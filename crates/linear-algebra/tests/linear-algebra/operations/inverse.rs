use crate::engine::*;

use crate::support::*;

#[test]
fn numeric_inverses_round_trip() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let inverse = inverse(ctx, a)?;
        assert_eq!(text(ctx, inverse), "matrix((-2, 1), (3/2, -1/2))");
        assert_eq!(
            text(ctx, product(ctx, a, inverse)?),
            "matrix((1, 0), (0, 1))"
        );
        Ok(())
    });
}

#[test]
fn symbolic_inverses_are_guarded_by_a_nonzero_determinant() {
    with_ctx(|ctx| {
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(
            text(ctx, inverse(ctx, s)?),
            "matrix((d/(-b·c + a·d), -b/(-b·c + a·d)), (-c/(-b·c + a·d), a/(-b·c + a·d)))  (-b·c + a·d ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn exactly_singular_matrices_raise() {
    with_ctx(|ctx| {
        let numeric = integers(ctx, &[&[1, 2], &[2, 4]]);
        assert_eq!(
            kind(inverse(ctx, numeric).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        let symbolic = matrix(ctx, &[&["x", "x"], &["1", "1"]]);
        assert_eq!(
            kind(inverse(ctx, symbolic).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        Ok(())
    });
}
