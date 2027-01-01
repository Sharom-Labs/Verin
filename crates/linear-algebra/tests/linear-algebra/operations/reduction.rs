use crate::engine::*;

use crate::support::*;

#[test]
fn reduced_row_echelon_form_pivots_rank_and_null_space() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[1, 2, 3], &[2, 4, 6]]);
        assert_eq!(
            text(ctx, row_reduce(ctx, a)?),
            "matrix((1, 2, 3), (0, 0, 0))"
        );
        let pivots = ctx.pivot_columns(a, PivotColumnsOptions::default())?;
        assert_eq!(pivots, [Integer::ZERO]);
        assert_eq!(rank(ctx, a)?, 1);
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        let first = ctx.vector(
            &[ctx.integer(Integer::from_i64(-2))?, one, zero],
            Default::default(),
        )?;
        let second = ctx.vector(
            &[ctx.integer(Integer::from_i64(-3))?, zero, one],
            Default::default(),
        )?;
        assert_eq!(null_space(ctx, a)?, [first, second]);
        Ok(())
    });
}

#[test]
fn full_rank_is_found_modulo_a_prime() {
    with_ctx(|ctx| {
        let a = integers(ctx, &[&[2, 1, 0], &[1, 3, 1], &[0, 1, 4]]);
        assert_eq!(rank(ctx, a)?, 3);
        assert!(null_space(ctx, a)?.is_empty());
        Ok(())
    });
}

#[test]
fn symbolic_reduction_selects_earliest_pivot_in_each_case() {
    with_ctx(|ctx| {
        let wide = matrix(ctx, &[&["x", "1"]]);
        let reduction = ctx.row_reduce(wide, Default::default())?;
        assert!(matches!(
            ctx.row_reduction_matrix(reduction, Default::default())
                .unwrap_err()
                .kind,
            ErrorKind::ShapeMismatch
        ));
        for (condition, pivot) in [("x = 2", 0), ("x = 0", 1)] {
            let case = ctx.matrix_when(reduction, parse(ctx, condition), Default::default())?;
            assert_eq!(
                ctx.row_reduction_pivot_columns(case, Default::default())?,
                [Integer::from_i64(pivot)]
            );
        }
        Ok(())
    });
}

#[test]
fn symbolic_rank_includes_exceptional_parameter_values() {
    with_ctx(|ctx| {
        let m = matrix(ctx, &[&["1", "x"], &["x", "1"]]);
        let rank = ctx.rank(m, RankOptions::default())?;
        for (condition, expected) in [("x = 1", "1"), ("x = -1", "1"), ("x = 0", "2")] {
            let observed = ctx.assume(
                rank,
                parse(ctx, condition),
                AssumeOptions {
                    refine: true,
                    ..Default::default()
                },
            )?;
            assert_eq!(
                text(ctx, observed).split_whitespace().next(),
                Some(expected)
            );
        }
        Ok(())
    });
}

#[test]
fn symbolic_null_space_selects_the_basis_for_each_rank() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["x", "0"]]);
        let space = ctx.null_space(a, NullSpaceOptions::default())?;
        let cases = ctx.matrix_cases(space, Default::default())?;
        assert_eq!(cases.len(), 2);
        assert!(matches!(
            ctx.basis(space, Default::default()).unwrap_err().kind,
            ErrorKind::ShapeMismatch
        ));
        let generic = ctx.matrix_generic(space, Default::default())?;
        assert_eq!(ctx.basis(generic, Default::default())?.len(), 1);
        let exceptional = ctx.matrix_when(space, parse(ctx, "x = 0"), Default::default())?;
        let basis = ctx.basis(exceptional, Default::default())?;
        assert_eq!(basis.len(), 2);
        assert!(shown(ctx, &basis).iter().all(|e| e.contains("x = 0")));
        Ok(())
    });
}

#[test]
fn null_space_with_large_alternating_coordinates_satisfies_every_row() {
    check_alternating_kernel(6, (1 << 33) + 1);
}

#[test]
#[ignore = "slow: checks the kernel of a larger system with wide cancelling terms"]
fn null_space_with_deep_alternating_coordinates_satisfies_every_row() {
    for scale in [101, (1 << 33) + 1] {
        check_alternating_kernel(20, scale);
    }
}

fn check_alternating_kernel(rank_expected: usize, scale: i64) {
    with_ctx(|ctx| {
        // x0 = -1, x_i = -scale*x_(i-1). Add dependent rows with both signs
        // so exact checks must carry across the limbs of huge, cancelling terms.
        let n = rank_expected;
        let mut rows = vec![vec![0; n + 1]; n + 2];
        rows[0][0] = 1;
        rows[0][n] = 1;
        for (i, row) in rows.iter_mut().enumerate().take(n).skip(1) {
            row[i] = 1;
            row[i - 1] = scale;
        }
        for j in 0..=n {
            rows[n][j] = 3 * rows[0][j] - 7 * rows[n - 1][j];
            rows[n + 1][j] = 5 * rows[n - 2][j] + 2 * rows[n - 1][j];
        }
        let refs: Vec<_> = rows.iter().map(Vec::as_slice).collect();
        let a = integers(ctx, &refs);
        let result = null_space(ctx, a)?;
        assert_eq!(result.len(), 1);
        let zero = ctx.integer(Integer::ZERO)?;
        let zero_rows = ctx.vector(&vec![zero; n + 2], Default::default())?;
        assert_eq!(product(ctx, a, result[0])?, zero_rows);
        assert_eq!(rank(ctx, a)?, n as i64);
        let zero_columns = ctx.vector(&vec![zero; n + 1], Default::default())?;
        assert_ne!(result[0], zero_columns);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercises modular reduction and both unlucky-prime fallbacks above the dense crossover"]
fn rational_reduction_preserves_the_kernel_and_earliest_pivots() {
    with_ctx(|ctx| {
        // Twenty independent equations (in reverse order), with a repeated
        // equation and eight interspersed free variables. Multiplying an
        // entire row by a fraction leaves both requested results unchanged.
        for (first, second, first_coordinate) in [
            ("2/7", "-3/7", "3/2"),
            ("1099511627791", "1", "-1/1099511627791"),
            ("2305843009213693951", "1", "-1/2305843009213693951"),
            ("2305843009213693951", "0", "0"),
        ] {
            let mut rows = vec![vec!["0"; 28]; 21];
            for (i, row) in rows.iter_mut().take(19).enumerate() {
                row[27 - i] = "1";
            }
            rows[19][0] = first;
            rows[19][1] = second;
            rows[20] = rows[19].clone();
            let refs: Vec<_> = rows.iter().map(Vec::as_slice).collect();
            let a = matrix(ctx, &refs);
            let pivots = ctx.pivot_columns(a, PivotColumnsOptions::default())?;
            assert_eq!(
                pivots,
                [0].into_iter()
                    .chain(9..28)
                    .map(Integer::from_i64)
                    .collect::<Vec<_>>()
            );
            assert_eq!(rank(ctx, a)?, 20);
            let basis = null_space(ctx, a)?;
            assert_eq!(basis.len(), 8);
            let scalar_zero = ctx.integer(Integer::ZERO)?;
            let zero = ctx.vector(&[scalar_zero; 21], Default::default())?;
            for (i, vector) in basis.into_iter().enumerate() {
                assert_eq!(product(ctx, a, vector)?, zero);
                let mut expected = vec![scalar_zero; 28];
                if i == 0 {
                    expected[0] = parse(ctx, first_coordinate);
                }
                expected[i + 1] = ctx.integer(Integer::ONE)?;
                assert_eq!(vector, ctx.vector(&expected, Default::default())?);
            }
        }
        Ok(())
    });
}

fn feasible_pivot_cases(conditions: &[(&str, Option<i64>)]) {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["a", "b"], &["2*a", "2*b"]]);
        let reduction = ctx.row_reduce(a, Default::default())?;
        let cases = ctx.matrix_cases(reduction, Default::default())?;
        // Exactly three feasible alternatives: a != 0; a = 0 and b != 0;
        // a = b = 0.  Neither 2*a nor 2*b can make an additional pivot.
        assert_eq!(cases.len(), 3, "{}", text(ctx, reduction));
        for &(condition, pivot) in conditions {
            let case = ctx.matrix_when(reduction, parse(ctx, condition), Default::default())?;
            assert_eq!(
                ctx.row_reduction_pivot_columns(case, Default::default())?,
                pivot.map(Integer::from_i64).into_iter().collect::<Vec<_>>()
            );
        }
        Ok(())
    });
}

#[test]
fn symbolic_reduction_does_not_publish_impossible_pivot_cases() {
    feasible_pivot_cases(&[("a = 1", Some(0))]);
}

#[test]
fn symbolic_reduction_selects_the_pivot_of_a_vanishing_column() {
    feasible_pivot_cases(&[("a = 0 ∧ b = 2", Some(1))]);
}

#[test]
fn symbolic_reduction_has_no_pivot_where_all_entries_vanish() {
    feasible_pivot_cases(&[("a = 0 ∧ b = 0", None)]);
}

#[test]
fn row_reduction_pivots_agree_with_a_specialized_matrix() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["a", "1"], &["1", "a"]]);
        let specialized = integers(ctx, &[&[1, 1], &[1, 1]]);
        let reduction = ctx.row_reduce(a, Default::default())?;
        let case = ctx.matrix_when(reduction, parse(ctx, "a = 1"), Default::default())?;
        assert_eq!(
            ctx.row_reduction_pivot_columns(case, Default::default())?,
            ctx.pivot_columns(specialized, Default::default())?
        );
        Ok(())
    });
}

fn check_dependent_first_column(lower: &str) {
    with_ctx(|ctx| {
        let matrix = matrix(ctx, &[&["a-b", "1"], &[lower, "1"]]);
        let reduction = ctx.row_reduce(matrix, Default::default())?;
        let mut pivots = ctx
            .matrix_cases(reduction, Default::default())?
            .into_iter()
            .map(|case| ctx.row_reduction_pivot_columns(case, Default::default()))
            .collect::<Result<Vec<_>, _>>()?;
        pivots.sort();
        // Two branches with a nonzero first pivot and one with the
        // zero first column. In the latter column 1 is the pivot.
        assert_eq!(
            pivots,
            [
                vec![Integer::ZERO],
                vec![Integer::ZERO, Integer::ONE],
                vec![Integer::ONE]
            ],
            "{lower}"
        );
        Ok(())
    });
}

#[test]
fn symbolic_reduction_excludes_nonzero_multiples_of_a_zero_pivot() {
    check_dependent_first_column("a*c-b*c");
}

#[test]
fn symbolic_reduction_sees_repeated_factors_written_as_powers() {
    check_dependent_first_column("a^2-a*b");
}

#[test]
fn symbolic_reduction_sees_a_zero_pivot_in_a_difference_of_squares() {
    check_dependent_first_column("a^2-b^2");
}

#[test]
fn algebraically_zero_entries_and_minors_are_not_pivots() {
    with_ctx(|ctx| {
        let a = matrix(
            ctx,
            &[&["sqrt(5+2*sqrt(6))", "sqrt(2)+sqrt(3)"], &["1", "1"]],
        );
        assert_eq!(
            ctx.pivot_columns(a, PivotColumnsOptions::default())?,
            [Integer::ZERO]
        );
        let a = matrix(ctx, &[&["sqrt(5+2*sqrt(6))-sqrt(2)-sqrt(3)", "1"]]);
        assert_eq!(
            ctx.pivot_columns(a, PivotColumnsOptions::default())?,
            [Integer::ONE]
        );
        Ok(())
    });
}
