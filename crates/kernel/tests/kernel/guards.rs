use std::sync::Arc;

use verin_kernel::*;

use crate::support::*;

fn x_over_x(ctx: &Ctx<'_>) -> Result<(Expr, Expr), Error> {
    let x = sym(ctx, "x");
    let inverse = ctx.power(x, int(ctx, -1))?;
    Ok((x, ctx.multiply(x, inverse)?))
}

#[test]
fn cancellation_keeps_the_lost_condition_as_a_guard() {
    with_ctx(|ctx| {
        let (x, q) = x_over_x(ctx)?;
        let NodeView::Guarded { value, conditions } = ctx.view(q)? else {
            panic!("expected a guard")
        };
        assert_eq!(value, int(ctx, 1));
        let expected = ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, int(ctx, 0)])?;
        assert_eq!(conditions, &[expected]);
        Ok(())
    });
}

#[test]
fn guards_float_up_through_construction() {
    with_ctx(|ctx| {
        let (_, q) = x_over_x(ctx)?;
        let y = sym(ctx, "y");
        let sum = ctx.add(q, y)?;
        let NodeView::Guarded { value, conditions } = ctx.view(sum)? else {
            panic!("expected a guard")
        };
        assert_eq!(value, ctx.add(int(ctx, 1), y)?);
        assert_eq!(conditions.len(), 1);
        // The same condition twice is kept once.
        let twice = ctx.add(sum, q)?;
        let NodeView::Guarded { conditions, .. } = ctx.view(twice)? else {
            panic!("expected a guard")
        };
        assert_eq!(conditions.len(), 1);
        Ok(())
    });
}

/// The test registry plus the constants `True` and `False` and a unary `f`.
fn extended() -> Arc<Registry> {
    let mut b = builder();
    for (builtin, name) in [
        (BuiltinFunction::True, "true"),
        (BuiltinFunction::False, "false"),
    ] {
        let constant = FunctionDescriptor {
            arity: Some(0),
            ..descriptor(name, FunctionProperties::default(), None)
        };
        b.builtin_function(builtin, constant).unwrap();
    }
    b.function(descriptor("f", FunctionProperties::default(), None))
        .unwrap();
    let keeps = FunctionProperties {
        keeps_argument_guards: true,
        ..FunctionProperties::default()
    };
    b.function(descriptor("branches", keeps, None)).unwrap();
    Arc::new(b.finish(DECLARED).unwrap())
}

fn not_zero(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(BuiltinFunction::NotEqual, &[e, int(ctx, 0)])
}

#[test]
fn guards_merge_into_one_sorted_set() {
    with_ctx(|ctx| {
        let (x, y, z) = (sym(ctx, "x"), sym(ctx, "y"), sym(ctx, "z"));
        let (cx, cy) = (not_zero(ctx, x)?, not_zero(ctx, y)?);
        assert_eq!(ctx.guarded(z, &[])?, z);
        let inner = ctx.guarded(z, &[cy])?;
        let outer = ctx.guarded(inner, &[cx, cy])?;
        let NodeView::Guarded { value, conditions } = ctx.view(outer)? else {
            panic!("expected a guard")
        };
        assert_eq!(value, z);
        assert_eq!(conditions, &[cx, cy]);
        // The order conditions arrive in does not matter.
        assert_eq!(ctx.guarded(z, &[cy, cx])?, outer);
        Ok(())
    });
}

#[test]
fn a_guarded_condition_contributes_its_own_guard() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let cx = not_zero(ctx, x)?;
        let guarded_condition = ctx.guarded(not_zero(ctx, y)?, &[cx])?;
        let e = ctx.guarded(int(ctx, 5), &[guarded_condition])?;
        let NodeView::Guarded { conditions, .. } = ctx.view(e)? else {
            panic!("expected a guard")
        };
        assert_eq!(conditions.len(), 2);
        for &condition in conditions {
            assert!(!matches!(ctx.view(condition)?, NodeView::Guarded { .. }));
        }
        Ok(())
    });
}

#[test]
fn a_true_guard_vanishes_and_a_false_guard_is_undefined() {
    with_registry(extended(), |ctx| {
        let x = sym(ctx, "x");
        let truth = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        let falsity = ctx.construct_builtin(BuiltinFunction::False, &[])?;
        assert_eq!(ctx.guarded(x, &[truth])?, x);
        let error = ctx.guarded(x, &[falsity]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::Undefined { .. }));
        Ok(())
    });
}

#[test]
fn guards_float_up_through_application() {
    with_registry(extended(), |ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let guarded = ctx.guarded(y, &[not_zero(ctx, x)?])?;
        let f = ctx.registry().function("f").unwrap();
        let call = ctx.construct(f, &[guarded])?;
        let NodeView::Guarded { value, .. } = ctx.view(call)? else {
            panic!("expected a guard")
        };
        assert_eq!(value, ctx.construct(f, &[y])?);
        let applied = ctx.apply(guarded, &[x])?;
        assert!(matches!(ctx.view(applied)?, NodeView::Guarded { .. }));
        Ok(())
    });
}

#[test]
fn a_function_that_keeps_argument_guards_keeps_them_in_place() {
    with_registry(extended(), |ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let guarded = ctx.guarded(y, &[not_zero(ctx, x)?])?;
        let branches = ctx.registry().function("branches").unwrap();
        for e in [
            ctx.construct(branches, &[guarded, x])?,
            ctx.apply(ctx.function_value(branches)?, &[guarded, x])?,
        ] {
            let NodeView::Call { arguments, .. } = ctx.view(e)? else {
                panic!("expected a call, not a guard")
            };
            assert_eq!(arguments, &[guarded, x]);
        }
        Ok(())
    });
}

#[test]
fn a_guard_on_a_bound_symbol_stays_where_the_symbol_is_bound() {
    let mut b = builder();
    for builtin in [BuiltinFunction::ForAll, BuiltinFunction::Tuple] {
        let held = FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        };
        let name = if builtin == BuiltinFunction::Tuple {
            "tuple"
        } else {
            "for_all"
        };
        b.builtin_function(builtin, descriptor(name, held, None))
            .unwrap();
    }
    for (name, binding) in [
        ("limit", SymbolBinding::Second { fewest: 3, most: 4 }),
        ("solve", SymbolBinding::SecondTuple),
    ] {
        let binds = FunctionProperties {
            binds_symbols: Some(binding),
            ..FunctionProperties::default()
        };
        b.function(descriptor(name, binds, None)).unwrap();
    }
    with_registry(Arc::new(b.finish(DECLARED).unwrap()), |ctx| {
        let (x, y, z) = (sym(ctx, "x"), sym(ctx, "y"), sym(ctx, "z"));
        let (on_x, on_y) = (not_zero(ctx, x)?, not_zero(ctx, y)?);
        let both = ctx.guarded(z, &[on_x, on_y])?;
        let inside = ctx.guarded(z, &[on_x])?;
        let names = ctx.construct_builtin(BuiltinFunction::Tuple, &[x])?;
        let limit = ctx.registry().function("limit").unwrap();
        let solve = ctx.registry().function("solve").unwrap();
        let for_all = BuiltinFunction::ForAll.id();
        for (function, arguments, expected) in [
            (for_all, vec![x, both], vec![x, inside]),
            (solve, vec![both, names], vec![inside, names]),
            (limit, vec![both, x, y], vec![inside, x, y]),
        ] {
            let call = ctx.construct(function, &arguments)?;
            assert_eq!(
                call,
                ctx.guarded(ctx.construct(function, &expected)?, &[on_y])?
            );
            let NodeView::Guarded { value, conditions } = ctx.view(call)? else {
                panic!("the condition on y holds outside, too")
            };
            assert_eq!(conditions, &[on_y]);
            let NodeView::Call { arguments, .. } = ctx.view(value)? else {
                panic!("expected a call")
            };
            assert_eq!(arguments, expected);
        }
        // The point of a limit is outside the scope of its variable.
        let call = ctx.construct(limit, &[z, x, inside])?;
        assert_eq!(
            call,
            ctx.guarded(ctx.construct(limit, &[z, x, z])?, &[on_x])?
        );
        Ok(())
    });
}
