use verin_kernel::*;
use verin_rewriting::{substitute, substitute_exact};

use super::{applied, divide, tuple};
use crate::support::*;

#[test]
fn replacements_happen_all_at_once() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let e = add(ctx, &[x, multiply(ctx, &[int(ctx, 2), y])]);
        let swapped = substitute(ctx, e, &[(x, y), (y, x)])?;
        assert_eq!(swapped, add(ctx, &[y, multiply(ctx, &[int(ctx, 2), x])]));
        Ok(())
    });
}

#[test]
fn results_are_rebuilt_through_construction() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let e = add(ctx, &[x, y]);
        assert_eq!(
            substitute(ctx, e, &[(y, x)])?,
            multiply(ctx, &[int(ctx, 2), x])
        );
        let reciprocal = divide(ctx, int(ctx, 1), x);
        let error = substitute(ctx, reciprocal, &[(x, int(ctx, 0))]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        Ok(())
    });
}

#[test]
fn calls_of_undefined_functions_are_keys() {
    with_ctx(|ctx| {
        let (t, x) = (symbol(ctx, "t"), symbol(ctx, "x"));
        let q = applied(ctx, "q", t);
        let e = tuple(ctx, &[call(ctx, "f", &[q]), power(ctx, q, int(ctx, 2))]);
        let expected = tuple(ctx, &[call(ctx, "f", &[x]), power(ctx, x, int(ctx, 2))]);
        assert_eq!(substitute(ctx, e, &[(q, x)])?, expected);
        Ok(())
    });
}

#[test]
fn other_keys_need_the_exact_form() {
    with_ctx(|ctx| {
        let (x, y, z, w) = (
            symbol(ctx, "x"),
            symbol(ctx, "y"),
            symbol(ctx, "z"),
            symbol(ctx, "w"),
        );
        let sum = add(ctx, &[x, y]);
        let e = call(ctx, "f", &[sum]);
        let error = substitute(ctx, e, &[(sum, z)]).unwrap_err();
        assert!(error.message.contains("substitute_exact"));
        assert_eq!(substitute_exact(ctx, e, &[(sum, z)])?, call(ctx, "f", &[z]));
        // Literal: `x + y` is not a node of `x + y + w`.
        let longer = add(ctx, &[x, y, w]);
        assert_eq!(substitute_exact(ctx, longer, &[(sum, z)])?, longer);
        let twice = substitute_exact(ctx, e, &[(sum, z), (sum, w)]).unwrap_err();
        assert!(matches!(twice.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn bound_symbols_are_not_replaced_and_never_captured() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let zero = int(ctx, 0);
        let body = relation(ctx, BuiltinFunction::Equal, add(ctx, &[x, y]), zero);
        let bound = ctx.construct_builtin(BuiltinFunction::ForAll, &[x, body])?;
        let result = substitute(ctx, bound, &[(x, int(ctx, 1)), (y, int(ctx, 2))])?;
        let expected_body = relation(
            ctx,
            BuiltinFunction::Equal,
            add(ctx, &[x, int(ctx, 2)]),
            zero,
        );
        assert_eq!(
            result,
            ctx.construct_builtin(BuiltinFunction::ForAll, &[x, expected_body])?
        );
        // The same body is shared with a position where x is free.
        let combined = tuple(ctx, &[body, bound]);
        let both = substitute(ctx, combined, &[(x, int(ctx, 1)), (y, int(ctx, 2))])?;
        let free = relation(ctx, BuiltinFunction::Equal, int(ctx, 3), zero);
        assert_eq!(both, tuple(ctx, &[free, result]));
        let captured = substitute(ctx, bound, &[(y, x)]).unwrap_err();
        assert!(matches!(captured.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

/// `a_k = g(a_(k-1), a_(k-1))`: 2^64 occurrences, 65 distinct nodes.
#[test]
fn shared_parts_are_rebuilt_once() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (mut a, mut b) = (call(ctx, "f", &[x]), call(ctx, "f", &[y]));
        for _ in 0..64 {
            a = call(ctx, "g", &[a, a]);
            b = call(ctx, "g", &[b, b]);
        }
        assert_eq!(substitute(ctx, a, &[(x, y)])?, b);
        Ok(())
    });
}

#[test]
fn a_condition_that_holds_only_where_defined_is_kept() {
    with_ctx(|ctx| {
        let (x, a) = (symbol(ctx, "x"), symbol(ctx, "a"));
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        let nonzero = relation(ctx, BuiltinFunction::NotEqual, x, zero);
        let e = ctx.guarded(one, &[nonzero])?;
        assert_eq!(substitute(ctx, e, &[(x, int(ctx, 2))])?, one);
        // `1/a` is not zero wherever it exists, but at `a = 0` it does not,
        // and neither does the value.
        let replaced = substitute(ctx, e, &[(x, divide(ctx, one, a))])?;
        assert_ne!(replaced, one);
        Ok(())
    });
}
