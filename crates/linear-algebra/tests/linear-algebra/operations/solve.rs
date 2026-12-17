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

#[test]
fn square_exact_solve_preserves_multiple_right_sides_and_singular_fallback() {
    with_ctx(|ctx| {
        let rows = [
            [2, 1, 0, 0, 0, 0],
            [0, 2, 1, 0, 0, 0],
            [0, 0, 2, 1, 0, 0],
            [0, 0, 0, 2, 1, 0],
            [0, 0, 0, 0, 2, 1],
            [1, 0, 0, 0, 0, 2],
        ];
        let a = integers(ctx, &rows.each_ref().map(|row| &row[..]));
        let b = integers(
            ctx,
            &[&[1, 2], &[0, 1], &[3, 1], &[4, 0], &[5, -1], &[6, 2]],
        );
        assert_eq!(product(ctx, a, solve(ctx, a, b)?)?, b);

        let mut rows = rows;
        rows[5] = rows[0];
        let deficient = integers(ctx, &rows.each_ref().map(|row| &row[..]));
        assert_eq!(rank(ctx, deficient)?, 5);
        assert_eq!(
            kind(inverse(ctx, deficient).unwrap_err()),
            ErrorKind::SingularMatrix
        );
        assert!(matches!(
            kind(solve(ctx, deficient, b).unwrap_err()),
            ErrorKind::Undefined { .. }
        ));
        let consistent = integers(ctx, &[&[1], &[0], &[3], &[4], &[5], &[1]]);
        let family = solve(ctx, deficient, consistent)?;
        let NodeView::Call {
            arguments: rows, ..
        } = ctx.view(family)?
        else {
            panic!("expected a solution matrix");
        };
        let NodeView::Call {
            arguments: last, ..
        } = ctx.view(rows[5])?
        else {
            panic!("expected a solution row");
        };
        let parameter = last[0];
        assert!(matches!(ctx.view(parameter)?, NodeView::Symbol { .. }));
        for point in [0, 3] {
            let value = ctx.integer(Integer::from_i64(point))?;
            let concrete = ctx.force(ctx.substitute_exact(
                family,
                &[(parameter, value)],
                SubstituteExactOptions::default(),
            )?)?;
            assert_eq!(product(ctx, deficient, concrete)?, consistent);
        }
        Ok(())
    });
}
