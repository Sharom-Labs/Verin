//! Integer domains change solvability and the free family's lattice, not
//! just the way a rational solution is printed.
use crate::{engine::SolvingOperations, support::*};

#[test]
fn fails_when_the_row_gcd_does_not_divide_the_rhs() {
    assert_eq!(
        solved_declared(
            &[("x", "Integers"), ("y", "Integers")],
            "4*x + 6*y = 3",
            "x,y"
        ),
        "FiniteSet()"
    );
}

#[test]
fn rational_coefficients_clear_without_changing_the_integer_solution() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Integers"), ("y", "Integers")]);
        let solved = solve_with(ctx, "x/2 + y/3 = 5/6 ∧ x - y = 0", "x,y", "auto")?;
        let one = parse(ctx, "1");
        assert_eq!(
            ctx.solution_values(solved, Default::default())?,
            vec![vec![one, one]]
        );
        Ok(())
    });
}

#[test]
fn definite_binary_quadratic_keeps_exact_integer_members_only() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Integers"), ("y", "Integers")]);
        let result = solve_with(ctx, "x^2 + x*y + y^2 + x = 2", "x,y", "auto")?;
        let got = ctx.solution_values(result, Default::default())?;
        let expected = [(1, -1), (-1, -1), (1, 0), (-2, 0), (-1, 2), (-2, 2)];
        assert_eq!(got.len(), expected.len());
        for (x, y) in expected {
            assert!(got.contains(&vec![
                parse(ctx, &x.to_string()),
                parse(ctx, &y.to_string())
            ]));
        }
        Ok(())
    });
}

#[test]
fn a_shifted_integer_sphere_keeps_all_points_after_qualifiers() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Integers"), ("y", "Integers"), ("z", "Integers")],
        );
        let answer = solve_with(
            ctx,
            "(x - 1)^2 + (y + 2)^2 + z^2 = 2 ∧ x != 1 ∧ z >= 0",
            "x,y,z",
            "auto",
        )?;
        let got = ctx.solution_values(answer, Default::default())?;
        let expected = [
            [0, -3, 0],
            [0, -1, 0],
            [2, -3, 0],
            [2, -1, 0],
            [0, -2, 1],
            [2, -2, 1],
        ];
        assert_eq!(got.len(), expected.len());
        for coordinates in expected {
            assert!(got.contains(&coordinates.map(|n| parse(ctx, &n.to_string())).to_vec()));
        }
        Ok(())
    });
}

#[test]
fn an_integer_sphere_is_finite_without_order_comparisons() {
    with_ctx(|ctx| {
        declare(
            ctx,
            &[("x", "Integers"), ("y", "Integers"), ("z", "Integers")],
        );
        let expected = [
            [1, 0, 0],
            [-1, 0, 0],
            [0, 1, 0],
            [0, -1, 0],
            [0, 0, 1],
            [0, 0, -1],
        ];
        for (problem, expected) in [
            ("x^2 + y^2 + z^2 = 1", &expected[..]),
            ("x^2 + y^2 + z^2 = 1 ∧ x != 0", &expected[..2]),
        ] {
            let answer = solve_with(ctx, problem, "x,y,z", "auto")?;
            let got = ctx.solution_values(answer, Default::default())?;
            assert_eq!(got.len(), expected.len());
            for coordinates in expected {
                assert!(got.contains(&coordinates.map(|n| parse(ctx, &n.to_string())).to_vec()));
            }
        }
        Ok(())
    });
}

#[test]
fn linear_bounds_make_a_strict_integer_system_finite() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Integers"), ("y", "Integers")]);
        for (problem, expected) in [
            ("x >= 1 ∧ y >= 1 ∧ 2*x + y < 5", vec![[1, 1], [1, 2]]),
            ("x >= 1 ∧ y >= 1 ∧ 2*x + y <= 2", vec![]),
        ] {
            let answer = solve_with(ctx, problem, "x,y", "auto")?;
            let got = ctx.solution_values(answer, Default::default())?;
            assert_eq!(got.len(), expected.len());
            for coordinates in expected {
                assert!(got.contains(&coordinates.map(|n| parse(ctx, &n.to_string())).to_vec()));
            }
        }
        Ok(())
    });
}

#[test]
fn a_positive_pell_unit_does_not_imply_a_negative_norm_solution() {
    assert_eq!(
        solved_declared(
            &[("x", "Integers"), ("y", "Integers")],
            "x^2 - 3*y^2 = -1",
            "x,y"
        ),
        "FiniteSet()"
    );
}
