//! Parameters: the cases cover every value without overlap, the generic
//! one first.
use crate::support::*;

#[test]
fn a_vanishing_coefficient_is_its_own_case() {
    assert_eq!(
        solved("a*x - 1", "x"),
        "Piecewise((FiniteSet(1/a), a ≠ 0), (FiniteSet(), a = 0))"
    );
}

#[test]
fn a_singular_parameter_value_is_solved_again() {
    assert_eq!(
        solved("a*x + y = 1 ∧ x + y = 2", "x, y"),
        "Piecewise((FiniteSet((-1/(a - 1), (2·a - 1)/(a - 1))), a - 1 ≠ 0), (FiniteSet(), a = 1))"
    );
}

#[test]
#[ignore = "slow: the special parameter value is substituted and solved again"]
fn a_dependent_system_at_a_parameter_value_is_a_family() {
    assert_eq!(
        solved("a*x + y = 2 ∧ x + y = 2", "x, y"),
        "Piecewise((FiniteSet((0, 2)), a - 1 ≠ 0), (ImageSet((-y + 2, y), y), a = 1))"
    );
}

#[test]
fn a_parameter_equation_is_a_condition() {
    assert_eq!(
        solved("x - 1 = 0 ∧ a = 0", "x"),
        "Piecewise((FiniteSet(1), a = 0), (FiniteSet(), ¬(a = 0)))"
    );
}
#[test]
fn a_vanishing_factor_independent_of_the_unknown_keeps_the_identity_case() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals"), ("x", "Reals")]);
        let answer = solve_with(ctx, "a*x*(exp(x) - 2)", "x", "auto")?;
        assert!(ctx.is_complete(answer, Default::default())?);
        let zero = ctx.when(answer, parse(ctx, "a = 0"), Default::default())?;
        let generic = ctx.when(answer, parse(ctx, "a != 0"), Default::default())?;
        let zero = ctx.solution_cases(zero, Default::default())?;
        let generic = ctx.solution_cases(generic, Default::default())?;
        assert_eq!(zero.len(), 1);
        assert_eq!(generic.len(), 1);
        assert_eq!(
            ctx.force(ctx.solution_set(zero[0][1], Default::default())?)?,
            parse(ctx, "ImageSet(x, x)")
        );
        let values = ctx.solution_values(generic[0][1], Default::default())?;
        assert_eq!(values.len(), 2);
        assert!(values.contains(&vec![parse(ctx, "0")]));
        assert!(values.contains(&vec![parse(ctx, "log(2)")]));
        Ok(())
    });
}

#[test]
fn a_zero_parameter_factor_keeps_the_poles_of_the_original_product_excluded() {
    use crate::engine::*;
    with_ctx(|ctx| {
        declare(ctx, &[("a", "Reals"), ("x", "Reals")]);
        let answer = solve_with(ctx, "a*x*(log(x) - log(2))", "x", "auto")?;
        let zero = ctx.when(answer, parse(ctx, "a = 0"), Default::default())?;
        assert!(ctx.is_complete(zero, Default::default())?);
        let selected = ctx.solution_cases(zero, Default::default())?;
        assert_eq!(selected.len(), 1);
        assert_eq!(
            ctx.force(ctx.solution_set(selected[0][1], Default::default())?)?,
            parse(ctx, "ImageSet(x, x, where=x != 0)")
        );
        Ok(())
    });
}
