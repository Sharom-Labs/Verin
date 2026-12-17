//! `as_equation`: for all placeholders, if `where` holds, pattern = becomes.

use cedar_kernel::*;
use cedar_rewriting::as_equation;

use crate::support::*;

fn parts<'w>(ctx: &Ctx<'w>, e: Expr) -> (FunctionId, &'w [Expr]) {
    match ctx.view(e).unwrap() {
        NodeView::Call {
            function,
            arguments,
        } => (function, arguments),
        other => panic!("expected a call, got {other:?}"),
    }
}

#[test]
fn an_unconditional_rule_is_an_equation_for_all_values() {
    with_ctx(|ctx| {
        let a = placeholder(ctx, "a");
        let equation = as_equation(ctx, rule(ctx, call(ctx, "f", &[a]), call(ctx, "g", &[a])))?;
        let (function, arguments) = parts(ctx, equation);
        assert_eq!(function, BuiltinFunction::ForAll.id());
        let [variable, statement] = *arguments else {
            panic!("one bound variable")
        };
        assert!(matches!(ctx.view(variable)?, NodeView::Symbol(_)));
        let expected = relation(
            ctx,
            BuiltinFunction::Equal,
            call(ctx, "f", &[variable]),
            call(ctx, "g", &[variable]),
        );
        assert_eq!(statement, expected);
        Ok(())
    });
}

#[test]
fn a_condition_becomes_a_hypothesis_and_domains_stay_on_the_variables() {
    with_ctx(|ctx| {
        let a = placeholder_in(ctx, "a", "Reals");
        let condition = relation(ctx, BuiltinFunction::Greater, a, int(ctx, 0));
        let equation = as_equation(ctx, rule_where(ctx, call(ctx, "f", &[a]), a, condition))?;
        let (_, arguments) = parts(ctx, equation);
        let [variable, statement] = *arguments else {
            panic!("one bound variable")
        };
        let NodeView::Symbol(id) = ctx.view(variable)? else {
            panic!("a symbol")
        };
        assert_eq!(ctx.symbol_definition(id)?.domain, Some(set(ctx, "Reals")));
        assert_eq!(parts(ctx, statement).0, BuiltinFunction::Implies.id());
        Ok(())
    });
}

#[test]
fn a_rule_without_placeholders_is_a_plain_equation() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let equation = as_equation(ctx, rule(ctx, call(ctx, "f", &[x]), x))?;
        assert_eq!(
            equation,
            relation(ctx, BuiltinFunction::Equal, call(ctx, "f", &[x]), x)
        );
        assert!(as_equation(ctx, x).is_err());
        Ok(())
    });
}
