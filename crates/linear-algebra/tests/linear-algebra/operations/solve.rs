use crate::engine::*;

use crate::support::*;

#[test]
fn unique_solutions() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[3, 4]]);
        let b = integers(ctx, &[&[5], &[6]]);
        assert_eq!(text(ctx, solve(ctx, a, b)?), "matrix((-4,), (9/2,))");
        Ok(())
    });
}

#[test]
fn symbolic_solutions_are_guarded() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["a", "1"], &["1", "1"]]);
        let b = integers(ctx, &[&[1], &[0]]);
        assert_eq!(
            text(ctx, solve(ctx, a, b)?),
            "matrix((1/(a - 1),), (-1/(a - 1),))  (a - 1 ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn families_get_fresh_parameters() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[2, 4, 6]]);
        let b = integers(ctx, &[&[1], &[2]]);
        assert_eq!(
            text(ctx, solve(ctx, a, b)?),
            "matrix((-3·_1 - 2·_0 + 1,), (_0,), (_1,))"
        );
        Ok(())
    });
}

#[test]
fn inconsistent_systems_have_no_solution() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2], &[2, 4]]);
        let b = integers(ctx, &[&[1], &[3]]);
        assert!(matches!(
            kind(solve(ctx, a, b).unwrap_err()),
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}
