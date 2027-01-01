//! Branch selection and the cap, through the public operation.
use verin_api::{ConditionsOperations, DistributePiecewiseOptions};
use verin_kernel::{BuiltinFunction as F, Integer, NodeView};

use crate::support::{int, relation, symbol, with_ctx};

#[test]
fn distribution_zips_only_equal_condition_lists() {
    with_ctx(|ctx| {
        let zero = int(ctx, 0);
        let truth = ctx.construct_builtin(F::True, &[])?;
        let x_zero = relation(ctx, F::Equal, symbol(ctx, "x"), zero);
        let y_zero = relation(ctx, F::Equal, symbol(ctx, "y"), zero);
        let piecewise =
            |yes, condition, no| ctx.construct_builtin(F::Piecewise, &[yes, condition, no, truth]);
        let (two, three) = (int(ctx, 2), int(ctx, 3));
        let a = piecewise(two, x_zero, three)?;
        let same = piecewise(three, x_zero, two)?;
        let distinct = piecewise(three, y_zero, two)?;
        let options = DistributePiecewiseOptions {
            maximum_branches: Some(Integer::from_i64(2)),
            ..Default::default()
        };
        assert_eq!(
            ctx.distribute_piecewise(ctx.power(a, same)?, options.clone())?,
            piecewise(int(ctx, 8), x_zero, int(ctx, 9))?
        );
        let original = ctx.power(a, distinct)?;
        let limited = ctx.distribute_piecewise(original, options)?;
        assert_eq!(ctx.force(limited)?, original);
        let full = ctx.distribute_piecewise(limited, Default::default())?;
        assert!(
            matches!(ctx.view(full)?, NodeView::Call { function, arguments } if function == F::Piecewise.id() && arguments.len() == 8)
        );
        Ok(())
    });
}

#[test]
fn distribution_does_not_take_a_choice_on_a_bound_symbol_outside() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        let truth = ctx.construct_builtin(F::True, &[])?;
        let positive = relation(ctx, F::Greater, x, zero);
        let choice = ctx.construct_builtin(F::Piecewise, &[x, positive, zero, truth])?;
        let names = ctx.construct_builtin(F::Tuple, &[x])?;
        let any_root = ctx.registry().function("any_root").unwrap();
        let e = ctx.construct(any_root, &[choice, names])?;
        assert_eq!(ctx.distribute_piecewise(e, Default::default())?, e);
        Ok(())
    });
}
