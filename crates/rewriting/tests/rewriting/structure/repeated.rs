use cedar_kernel::*;
use cedar_rewriting::{LiftedExpression, lift_repeated};

use super::{divide, subtract, tuple};
use crate::support::*;

fn fresh(ctx: &Ctx<'_>, index: u32) -> Expr {
    ctx.fresh_symbol(index, SymbolOptions::default()).unwrap()
}

#[test]
fn nothing_repeated_gives_the_expression_back() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let e = tuple(ctx, &[x, x, add(ctx, &[x, y]), call(ctx, "f", &[y])]);
        let lifted = lift_repeated(ctx, e)?;
        assert_eq!(
            lifted,
            LiftedExpression {
                definitions: vec![],
                expression: e
            }
        );
        Ok(())
    });
}

/// Griewank's baby example, with `f` for `sin` and `g` for `exp`: the
/// shared sum `x/y - g(y)` is a group of the three-term sum.
#[test]
fn a_sum_inside_another_is_shared() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let ratio = divide(ctx, x, y);
        let g = call(ctx, "g", &[y]);
        let first = subtract(ctx, add(ctx, &[call(ctx, "f", &[ratio]), ratio]), g);
        let e = multiply(ctx, &[first, subtract(ctx, ratio, g)]);
        let lifted = lift_repeated(ctx, e)?;
        let (s0, s1) = (fresh(ctx, 0), fresh(ctx, 1));
        assert_eq!(
            lifted.definitions,
            vec![(s0, ratio), (s1, subtract(ctx, s0, g))]
        );
        let f = call(ctx, "f", &[s0]);
        assert_eq!(lifted.expression, multiply(ctx, &[s1, add(ctx, &[s1, f])]));
        Ok(())
    });
}

/// `a + b + c` and `a + b + d` share `a + b`; products likewise.
#[test]
fn shared_parts_of_sums_and_products_are_groups() {
    with_ctx(|ctx| {
        let [a, b, c, d] = ["a", "b", "c", "d"].map(|name| symbol(ctx, name));
        let e = tuple(
            ctx,
            &[
                add(ctx, &[a, b, c]),
                add(ctx, &[a, b, d]),
                multiply(ctx, &[a, b, c]),
                multiply(ctx, &[a, b, d]),
            ],
        );
        let lifted = lift_repeated(ctx, e)?;
        let (s0, s1) = (fresh(ctx, 0), fresh(ctx, 1));
        assert_eq!(
            lifted.definitions,
            vec![(s0, add(ctx, &[a, b])), (s1, multiply(ctx, &[a, b]))]
        );
        assert_eq!(
            lifted.expression,
            tuple(
                ctx,
                &[
                    add(ctx, &[s0, c]),
                    add(ctx, &[s0, d]),
                    multiply(ctx, &[s1, c]),
                    multiply(ctx, &[s1, d]),
                ]
            )
        );
        Ok(())
    });
}

#[test]
fn containers_and_the_whole_expression_are_never_definitions() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let sum = add(ctx, &[x, y]);
        let row = tuple(ctx, &[sum, sum]);
        let e = tuple(ctx, &[row, row]);
        let lifted = lift_repeated(ctx, e)?;
        let s0 = fresh(ctx, 0);
        assert_eq!(lifted.definitions, vec![(s0, sum)]);
        let reduced_row = tuple(ctx, &[s0, s0]);
        assert_eq!(lifted.expression, tuple(ctx, &[reduced_row, reduced_row]));
        Ok(())
    });
}

#[test]
fn fresh_symbols_follow_those_in_the_input() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let old = fresh(ctx, 4);
        let part = call(ctx, "f", &[add(ctx, &[x, old])]);
        let e = tuple(ctx, &[part, part]);
        let lifted = lift_repeated(ctx, e)?;
        assert_eq!(lifted.definitions, vec![(fresh(ctx, 5), part)]);
        Ok(())
    });
}

#[test]
fn the_list_form_reads_back() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let part = call(ctx, "f", &[x]);
        let lifted = lift_repeated(ctx, call(ctx, "g", &[part, part]))?;
        let list = lifted.to_list();
        assert_eq!(list.len(), 3);
        assert_eq!(LiftedExpression::from_list(&list), Some(lifted));
        assert_eq!(LiftedExpression::from_list(&list[..2]), None);
        Ok(())
    });
}
