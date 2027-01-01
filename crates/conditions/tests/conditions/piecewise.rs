//! Branch selection and the cap, through the public operation.
use verin_api::{ConditionsOperations, DistributePiecewiseOptions};
use verin_kernel::{BuiltinFunction as F, Integer, NodeView};

use crate::support::{int, member, relation, symbol, with_ctx};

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

#[test]
fn distribution_does_not_ask_a_later_operand_of_a_connective() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let nonzero = relation(ctx, F::NotEqual, x, zero);
        // Undefined at x = 0, where the conjunction is false.
        let choice = ctx.construct_builtin(F::Piecewise, &[x, nonzero])?;
        let second = relation(ctx, F::Equal, choice, one);
        let both = ctx.construct_builtin(F::And, &[nonzero, second])?;
        assert_eq!(ctx.distribute_piecewise(both, Default::default())?, both);
        // The first operand is always asked.
        let both = ctx.construct_builtin(F::And, &[second, nonzero])?;
        assert_ne!(ctx.distribute_piecewise(both, Default::default())?, both);
        Ok(())
    });
}

#[test]
fn distribution_keeps_a_test_that_is_decided_only_where_defined() {
    with_ctx(|ctx| {
        let truth = ctx.construct_builtin(F::True, &[])?;
        let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
        let reciprocal = ctx.power(member(ctx, "x", "Reals"), int(ctx, -2))?;
        // `x**-2` is positive wherever it exists, so the facts refute one
        // test and prove the other. At `x = 0` there is no value.
        for (relation_with_zero, fact_alone) in [(F::Less, 3), (F::GreaterOrEqual, 2)] {
            let test = relation(ctx, relation_with_zero, reciprocal, zero);
            let value = ctx.construct_builtin(F::Piecewise, &[one, test, two, truth])?;
            let sum = ctx.add(value, one)?;
            let folded = ctx.distribute_piecewise(sum, Default::default())?;
            assert_ne!(ctx.force(folded)?, int(ctx, fact_alone));
        }
        Ok(())
    });
}
