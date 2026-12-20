//! Polynomial systems through lexicographic Gröbner bases.
use crate::support::*;

#[test]
fn a_triangular_system_with_rational_roots() {
    assert_eq!(
        solved("a^2 - 1 = 0 ∧ b - a - 2 = 0", "a, b"),
        "FiniteSet((-1, 1), (1, 3))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then four root values substituted into the shape"]
fn a_system_in_shape_position_gives_root_values() {
    assert_eq!(
        solved("x^2 + y^2 - 4 = 0 ∧ x*y - 1 = 0", "x, y"),
        "FiniteSet((root((t ↦ -4·t² + t⁴ + 1), 1), root((t ↦ -4·t² + t⁴ + 1), 0)), (root((t ↦ -4·t² + t⁴ + 1), 0), root((t ↦ -4·t² + t⁴ + 1), 1)), (root((t ↦ -4·t² + t⁴ + 1), 3), root((t ↦ -4·t² + t⁴ + 1), 2)), (root((t ↦ -4·t² + t⁴ + 1), 2), root((t ↦ -4·t² + t⁴ + 1), 3)))"
    );
}

#[test]
fn an_inconsistent_system_has_no_solution() {
    assert_eq!(solved("x*y - 1 = 0 ∧ x = 0", "x, y"), "FiniteSet()");
}

#[test]
fn a_positive_dimensional_system_is_unsolved() {
    assert_eq!(
        solved("x^2 - y^2 = 0 ∧ x^3 - x*y^2 = 0", "x, y"),
        "solve((-y² + x² = 0, -x·y² + x³ = 0), (x, y))"
    );
}

#[test]
#[ignore = "slow: a lexicographic basis, then each root solved again"]
fn rational_roots_are_solved_again_below() {
    let answer = with_ctx(|ctx| {
        let result = solve_with(ctx, "x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y", "groebner")?;
        Ok(cases_text(ctx, result))
    });
    assert_eq!(answer, "FiniteSet((-ⅈ, -1), (ⅈ, -1), (-1, 1), (1, 1))");
}

#[test]
#[ignore = "slow: each root of the eliminated equation solved again"]
fn elimination_by_substitution_finds_the_same_solutions() {
    assert_eq!(
        solved("x^2 - y = 0 ∧ y^2 - 1 = 0", "x, y"),
        "FiniteSet((-1, 1), (1, 1), (-ⅈ, -1), (ⅈ, -1))"
    );
}

#[test]
#[ignore = "slow: two independent exact eliminations with irrational lifts"]
fn resultant_lifts_irrational_coordinates_without_a_pole() {
    let input = "x^2 + y^2 = 4 ∧ x*y = 1";
    with_ctx(|ctx| {
        let expected = solve_with(ctx, input, "x, y", "groebner")?;
        assert_eq!(solve_with(ctx, input, "x, y", "resultant")?, expected);
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact lexicographic basis and algebraic fibre solving"]
fn a_quadratic_fibre_over_an_irrational_root_keeps_exactly_the_real_solutions() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals")]);
        let result = solve_with(ctx, "x^2 = y ∧ y^2 = 2", "x, y", "groebner")?;
        assert!(
            ctx.is_complete(result, IsCompleteOptions::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let actual = ctx.solution_set(result, Default::default())?;
        assert_eq!(
            actual,
            parse(ctx, "FiniteSet((-2^(1/4), sqrt(2)), (2^(1/4), sqrt(2)))"),
            "{}",
            text(ctx, actual)
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: a lexicographic basis with two nested algebraic fibres"]
fn successive_irrational_fibres_keep_the_right_real_branches() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("y", "Reals"), ("z", "Reals")]);
        let result = solve_with(ctx, "x^2 = y ∧ y^2 = z ∧ z^2 = 2", "x, y, z", "groebner")?;
        assert!(
            ctx.is_complete(result, IsCompleteOptions::default())?,
            "{}",
            cases_text(ctx, result)
        );
        let actual = ctx.solution_set(result, Default::default())?;
        assert_eq!(
            actual,
            parse(
                ctx,
                "FiniteSet((-2^(1/8), 2^(1/4), sqrt(2)), (2^(1/8), 2^(1/4), sqrt(2)))"
            ),
            "{}",
            text(ctx, actual)
        );
        Ok(())
    });
}

#[test]
fn a_nonzero_residual_excludes_the_vanishing_pivot_fibre() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let result = solve_with(ctx, "(t^2 - 1)*y = 3", "t, y", "auto")?;
        assert!(ctx.is_complete(result, IsCompleteOptions::default())?);
        let actual = ctx.solution_set(result, Default::default())?;
        let expected = parse(ctx, "ImageSet((t, 3/(t^2 - 1)), t, where=t^2 - 1 != 0)");
        assert_eq!(actual, expected, "{}", text(ctx, actual));
        assert_eq!(parse(ctx, &text(ctx, actual)), actual);
        Ok(())
    });
}
