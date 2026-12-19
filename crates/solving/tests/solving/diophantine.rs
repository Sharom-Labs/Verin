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
