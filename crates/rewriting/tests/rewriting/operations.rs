//! The dispatched operations, as the bindings call them.

use verin_kernel::*;

use crate::support::*;

fn absent() -> Value {
    Value::Nothing
}

#[test]
fn replace_matching_takes_a_pattern_with_becomes() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let x = symbol(ctx, "x");
        let arguments = [
            Value::Expr(call(ctx, "f", &[call(ctx, "f", &[x])])),
            Value::List(vec![Value::Expr(call(ctx, "f", &[a]))]),
            Value::Expr(call(ctx, "g", &[a])),
            absent(),
            Value::Bool(true),
            Value::Text("outermost".into()),
            Value::Integer(Integer::from_i64(100)),
        ];
        let result = ctx.call_named("replace_matching", &arguments)?;
        assert_eq!(result, Value::Expr(call(ctx, "g", &[call(ctx, "g", &[x])])));
        Ok(())
    });
}

#[test]
fn replace_matching_explains_its_mistakes() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let x = symbol(ctx, "x");
        let base = |rules: Value, order: &str| {
            vec![
                Value::Expr(x),
                rules,
                absent(),
                absent(),
                Value::Bool(false),
                Value::Text(order.into()),
                Value::Integer(Integer::from_i64(100)),
            ]
        };
        let pattern = Value::List(vec![Value::Expr(call(ctx, "f", &[a]))]);
        let error = ctx
            .call_named("replace_matching", &base(pattern, "outermost"))
            .unwrap_err();
        assert!(error.message.contains("becomes="), "{}", error.message);
        let rules = Value::List(vec![Value::Expr(rule(ctx, a, a))]);
        let error = ctx
            .call_named("replace_matching", &base(rules, "outer"))
            .unwrap_err();
        assert!(error.message.contains("outermost"), "{}", error.message);
        Ok(())
    });
}

#[test]
fn rule_pattern_variables_and_as_equation_are_dispatched() {
    with_ctx(|ctx| {
        let names = ctx.call_named(
            "pattern_variables",
            &[Value::Text("a b".into()), absent(), absent(), absent()],
        )?;
        let Value::List(items) = names else {
            panic!("a list")
        };
        assert_eq!(items.len(), 2);
        let Value::Expr(a) = items[0] else {
            panic!("an expression")
        };
        let single = ctx.call_named(
            "pattern_variable",
            &[Value::Text("a".into()), absent(), absent(), absent()],
        )?;
        assert_eq!(single, Value::Expr(a));
        let made = ctx.call_named(
            "rule",
            &[Value::Expr(call(ctx, "f", &[a])), Value::Expr(a), absent()],
        )?;
        assert_eq!(made, Value::Expr(rule(ctx, call(ctx, "f", &[a]), a)));
        let Value::Expr(made) = made else {
            panic!("an expression")
        };
        let equation = ctx.call_named("as_equation", &[Value::Expr(made)])?;
        assert!(matches!(equation, Value::Expr(_)));
        Ok(())
    });
}
