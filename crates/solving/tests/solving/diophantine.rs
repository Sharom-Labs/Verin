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
