use crate::support::*;
use verin_api::{RewritingOperations, SolvingOperations};

#[test]
fn sums_of_principal_logs_keep_only_defined_roots_with_zero_phase() {
    with_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (residual, expected) in [
            ("log(x)+log(4*x)", Some("1/2")),
            ("log(x)-log(-x-2)", Some("-1")),
            ("log(x)-log(2*x)", None),
            ("log(x)-log(x+3)-log(6)", Some("-18/5")),
        ] {
            let result = solve_with(ctx, residual, "x", "auto")?;
            assert!(ctx.is_complete(result, Default::default())?, "{residual}");
            let values = ctx.solution_values(result, Default::default())?;
            match expected {
                None => assert!(values.is_empty(), "{residual}"),
                Some(expected) => {
                    assert_eq!(values, vec![vec![parse(ctx, expected)]], "{residual}")
                }
            }
        }
        Ok(())
    });
}
