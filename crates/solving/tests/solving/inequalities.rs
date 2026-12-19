//! Real sign cells use exact algebraic cuts, including common roots and
//! unlike roots where rounded approximations could coincide.
use crate::{engine::SolvingOperations, support::*};

#[test]
fn a_shared_irrational_cut_can_be_an_isolated_solution() {
    assert_eq!(
        solved_declared(&[("x", "Reals")], "x^2 <= 2 ∧ 2*x^2 >= 4 ∧ x > 0", "x",),
        "FiniteSet(√2)"
    );
}

#[test]
#[ignore = "slow: high-precision separation of very close irrational cuts"]
fn distinct_close_cuts_are_not_merged() {
    use crate::engine::NodeView;

    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let result = solve_with(
            ctx,
            "x^2 > 2 ∧ x^2 <= 200000000000000000001/100000000000000000000 ∧ x > 0",
            "x",
            "auto",
        )?;
        let symbols = ctx.solution_introduced_symbols(result, Default::default())?;
        let [s] = symbols.as_slice() else {
            panic!(
                "expected one nonempty interval: {}",
                cases_text(ctx, result)
            );
        };
        let NodeView::Symbol(s) = ctx.view(*s)? else {
            unreachable!()
        };
        let domain = ctx.symbol_definition(s)?.domain.unwrap();
        assert_eq!(
            domain,
            parse(
                ctx,
                "Interval(sqrt(2), sqrt(200000000000000000001/100000000000000000000), true, false)"
            )
        );
        Ok(())
    });
}
