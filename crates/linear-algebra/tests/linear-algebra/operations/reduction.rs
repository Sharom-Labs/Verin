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
        assert_eq!(
            shown(ctx, &null_space(ctx, a)?),
            ["matrix((-2,), (1,), (0,))", "matrix((-3,), (0,), (1,))"]
        );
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
fn symbolic_reduction_is_guarded_by_its_pivots() {
    with_ctx(|ctx| {
        // Square with a nonzero determinant: the identity, where it is nonzero.
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(
            text(ctx, row_reduce(ctx, s)?),
            "matrix((1, 0), (0, 1))  (-b·c + a·d ≠ 0)"
        );
        let wide = matrix(ctx, &[&["a", "b", "1"]]);
        assert_eq!(
            text(ctx, row_reduce(ctx, wide)?),
            "matrix((1, b/a, 1/a))  (a ≠ 0)"
        );
        Ok(())
    });
}

#[test]
fn symbolic_rank_is_generic() {
    with_ctx(|ctx| {
        // The rank for all values outside a proper algebraic subset.
        let s = matrix(ctx, &[&["a", "b"], &["c", "d"]]);
        assert_eq!(rank(ctx, s)?, 2);
        Ok(())
    });
}

#[test]
fn symbolic_null_spaces_are_guarded() {
    with_ctx(|ctx| {
        let dependent = matrix(ctx, &[&["x", "1"], &["x**2", "x"]]);
        assert_eq!(
            shown(ctx, &null_space(ctx, dependent)?),
            ["matrix((-1/x,), (1,))  (x ≠ 0)"]
        );
        Ok(())
    });
}

#[test]
fn null_space_with_large_alternating_coordinates_satisfies_every_row() {
    with_ctx(|ctx| {
        for scale in [101, (1 << 33) + 1] {
            // x0 = -1, x_i = -scale*x_(i-1). Add dependent rows with both signs
            // so exact checks must carry across the limbs of huge, cancelling terms.
            const RANK: usize = 20;
            let mut rows = vec![vec![0; RANK + 1]; RANK + 2];
            rows[0][0] = 1;
            rows[0][RANK] = 1;
            for (i, row) in rows.iter_mut().enumerate().take(RANK).skip(1) {
                row[i] = 1;
                row[i - 1] = scale;
            }
            for j in 0..=RANK {
                rows[RANK][j] = 3 * rows[0][j] - 7 * rows[RANK - 1][j];
                rows[RANK + 1][j] = 5 * rows[RANK - 2][j] + 2 * rows[RANK - 1][j];
            }
            let refs: Vec<_> = rows.iter().map(Vec::as_slice).collect();
            let a = integers(ctx, &refs);
            let result = null_space(ctx, a)?;
            assert_eq!(result.len(), 1);
            let zero = integers(ctx, &[&[0][..]; RANK + 2]);
            assert_eq!(product(ctx, a, result[0])?, zero);
            assert_eq!(rank(ctx, a)?, RANK as i64);
            assert_ne!(result[0], integers(ctx, &[&[0][..]; RANK + 1]));
        }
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
            let zero = integers(ctx, &[&[0][..]; 21]);
            for (i, vector) in basis.into_iter().enumerate() {
                assert_eq!(product(ctx, a, vector)?, zero);
                let mut expected: Vec<&[&str]> = vec![&["0"]; 28];
                let first_coord = [first_coordinate];
                if i == 0 {
                    expected[0] = &first_coord;
                }
                expected[i + 1] = &["1"];
                assert_eq!(vector, matrix(ctx, &expected));
            }
        }
        Ok(())
    });
}
