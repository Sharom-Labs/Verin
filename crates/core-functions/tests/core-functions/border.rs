//! An operation run by `keeping` cannot return a result that forgot where
//! its arguments are defined.

use verin_core_functions::border::{keeping, keeping_cases};

use super::*;

fn conditions<'w>(ctx: &Ctx<'w>, value: &Value) -> &'w [Expr] {
    let Value::Expr(e) = value else {
        panic!("expected an expression")
    };
    match ctx.view(*e).unwrap() {
        NodeView::Guarded { conditions, .. } => conditions,
        _ => &[],
    }
}

#[test]
fn a_result_gets_the_conditions_it_does_not_show() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])?;
        let arguments = [Value::Expr(one), Value::Expr(inverse)];
        // Neither opened nor mentioned: the second argument still counts.
        let result = keeping(ctx, &arguments, |ctx, input| input.attach(ctx, one))?;
        assert_eq!(conditions(ctx, &result), &[nonzero]);
        let result = keeping(ctx, &arguments, |ctx, input| input.attach(ctx, inverse))?;
        assert_eq!(conditions(ctx, &result), &[] as &[Expr]);
        Ok(())
    });
}

#[test]
fn every_item_of_a_list_gets_them() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])?;
        let arguments = [Value::List(vec![Value::Expr(inverse)])];
        let result = keeping(ctx, &arguments, |ctx, input| {
            input.attach_all(ctx, &[one, inverse])
        })?;
        let Value::List(items) = result else {
            panic!("expected a list")
        };
        assert_eq!(conditions(ctx, &items[0]), &[nonzero]);
        assert!(conditions(ctx, &items[1]).is_empty());
        Ok(())
    });
}

#[test]
fn outer_and_required_conditions_survive_a_new_description() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
        let nonzero = |e| ctx.construct_builtin(BuiltinFunction::NotEqual, &[e, zero]);
        let (x_nonzero, y_nonzero) = (nonzero(x)?, nonzero(y)?);
        let arguments = [Value::Expr(ctx.guarded(one, &[x_nonzero])?)];
        let result = keeping(ctx, &arguments, |ctx, mut input| {
            assert_eq!(input.open(ctx, 0)?, Some(one));
            input.redescribe(&[], [y_nonzero], "the test says so");
            input.attach(ctx, zero)
        })?;
        let found = conditions(ctx, &result);
        assert_eq!(found.len(), 2);
        assert!(found.contains(&x_nonzero) && found.contains(&y_nonzero));
        Ok(())
    });
}

#[test]
fn every_case_gets_them_besides_its_own() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let (zero, one) = (integer(ctx, 0), integer(ctx, 1));
        let inverse = ctx.power(x, integer(ctx, -1))?;
        let nonzero = ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])?;
        let case = ctx.construct_builtin(BuiltinFunction::Equal, &[y, zero])?;
        let arguments = [Value::Expr(inverse)];
        let results = keeping_cases(ctx, &arguments, |ctx, input| {
            let mut cases = input.into_cases(ctx)?;
            assert_eq!(cases.conditions(), &[nonzero]);
            cases.add(ctx, one, &[case])?;
            cases.add(ctx, zero, &[])?;
            Ok(cases)
        })?;
        assert_eq!(results[0], ctx.guarded(one, &[case, nonzero])?);
        assert_eq!(results[1], ctx.guarded(zero, &[nonzero])?);
        Ok(())
    });
}
