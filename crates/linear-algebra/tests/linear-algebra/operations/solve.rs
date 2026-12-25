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

#[test]
#[ignore = "slow: checks multiple exact systems above the dense crossover"]
fn dense_exact_solve_keeps_large_and_small_rational_solutions() {
    with_ctx(|ctx| {
        // The upper-triangular first row makes the exceptional first pivot
        // easy to specify; the other rows mix enough variables to require
        // genuine back substitution and distinguish the two right sides.
        for (n, first) in [
            (24, 7),
            (24, 1_073_741_827),
            (24, 2_305_843_009_213_693_951),
            (24, 2_147_483_647),
            (64, 263),
            (64, 4096),
        ] {
            let mut rows: Vec<Vec<i64>> = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            if i == j {
                                if i == 0 { first } else { 3 }
                            } else if j > i {
                                ((i + j) % 4) as i64
                            } else {
                                0
                            }
                        })
                        .collect()
                })
                .collect();
            if first == 4096 {
                // The leading 2 by 2 determinant is the lifting prime;
                // the rational system is nonetheless nonsingular.
                rows[0][1] = 1;
                rows[1][0] = 39;
                rows[1][1] = 32_768;
            }
            // Force row swaps without changing nonsingularity.
            rows.rotate_left(1);
            let rhs: Vec<Vec<i64>> = (0..n).map(|i| vec![i as i64, 1 - i as i64]).collect();
            let a = integers(ctx, &rows.iter().map(Vec::as_slice).collect::<Vec<_>>());
            if first == 7 {
                let small: Vec<_> = (0..n)
                    .map(|i| {
                        if i % 2 == 0 {
                            &["-1/2", "2/3"][..]
                        } else {
                            &["1/3", "-1/4"][..]
                        }
                    })
                    .collect();
                let expected = matrix(ctx, &small);
                let b = product(ctx, a, expected)?;
                assert_eq!(solve(ctx, a, b)?, expected);
                continue;
            }
            let b = integers(ctx, &rhs.iter().map(Vec::as_slice).collect::<Vec<_>>());
            assert_eq!(product(ctx, a, solve(ctx, a, b)?)?, b);
        }
        Ok(())
    });
}

#[test]
fn disguised_algebraic_zero_does_not_turn_an_inconsistent_system_into_a_solution() {
    with_ctx(|ctx| {
        let left = matrix(
            ctx,
            &[&["sqrt(5+2*sqrt(6))", "sqrt(2)+sqrt(3)"], &["1", "1"]],
        );
        let right = integers(ctx, &[&[1], &[0]]);
        assert!(matches!(
            kind(solve(ctx, left, right).unwrap_err()),
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}

#[test]
fn a_solution_that_erases_a_logarithm_keeps_its_source_domain() {
    with_ctx(|ctx| {
        let left = matrix(ctx, &[&["1", "log(x)"], &["0", "1"]]);
        let right = integers(ctx, &[&[1], &[0]]);
        let answer = solve(ctx, left, right)?;
        let x = parse(ctx, "x");
        let at = |n| {
            ctx.force(ctx.substitute_exact(
                answer,
                &[(x, ctx.integer(Integer::from_i64(n))?)],
                SubstituteExactOptions::default(),
            )?)
        };
        assert_eq!(at(1)?, right);
        assert!(matches!(
            kind(at(0).unwrap_err()),
            ErrorKind::Undefined { .. }
        ));
        Ok(())
    });
}
