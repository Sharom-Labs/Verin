use cedar_kernel::*;
use cedar_rewriting::operation_count;

use super::{divide, subtract, tuple};
use crate::support::*;

fn count(ctx: &Ctx<'_>, e: Expr) -> i64 {
    operation_count(ctx, e, false).unwrap().to_i64().unwrap()
}

#[test]
fn sums_and_products_count_one_less_than_their_arguments() {
    with_ctx(|ctx| {
        let (x, y, z) = (symbol(ctx, "x"), symbol(ctx, "y"), symbol(ctx, "z"));
        assert_eq!(count(ctx, add(ctx, &[x, y, z])), 2);
        assert_eq!(count(ctx, multiply(ctx, &[x, y, z])), 2);
        assert_eq!(count(ctx, subtract(ctx, x, y)), 2);
        assert_eq!(count(ctx, divide(ctx, x, y)), 2);
        assert_eq!(count(ctx, power(ctx, x, int(ctx, 2))), 1);
        assert_eq!(count(ctx, call(ctx, "f", &[add(ctx, &[x, y])])), 2);
        assert_eq!(count(ctx, x), 0);
        assert_eq!(count(ctx, int(ctx, 7)), 0);
        Ok(())
    });
}

#[test]
fn containers_and_holds_cost_nothing() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let sum = add(ctx, &[x, y]);
        let product = multiply(ctx, &[x, y]);
        assert_eq!(count(ctx, tuple(ctx, &[sum, product])), 2);
        let held = ctx.construct_builtin(BuiltinFunction::Hold, &[sum])?;
        assert_eq!(count(ctx, held), 1);
        Ok(())
    });
}

#[test]
fn every_occurrence_counts_unless_unique() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let a = add(ctx, &[x, y]);
        let e = call(ctx, "g", &[a, a]);
        assert_eq!(count(ctx, e), 3);
        assert_eq!(operation_count(ctx, e, true)?.to_i64(), Some(2));
        Ok(())
    });
}

/// `a_k = g(a_(k-1), a_(k-1))` written out has `2^(k+1) - 1` operations:
/// beyond 64 bits at `k = 70`, counted exactly in one visit per node.
#[test]
fn counts_beyond_64_bits_are_exact() {
    with_ctx(|ctx| {
        let mut a = add(ctx, &[symbol(ctx, "x"), symbol(ctx, "y")]);
        for _ in 0..70 {
            a = call(ctx, "g", &[a, a]);
        }
        assert_eq!(
            operation_count(ctx, a, false)?.to_decimal(),
            "2361183241434822606847"
        );
        assert_eq!(operation_count(ctx, a, true)?.to_i64(), Some(71));
        Ok(())
    });
}
