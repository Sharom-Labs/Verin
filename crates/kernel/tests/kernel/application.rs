//! Applying lambdas and operators: nested binders, shared bodies, and
//! applications without end.

use std::sync::Arc;

use verin_kernel::*;

use crate::support::*;

/// The test registry with tuples and quantifiers, which hold their parts.
fn with_binders<R>(body: impl FnOnce(&Ctx<'_>) -> Result<R, Error>) -> R {
    let mut builder = builder();
    for (function, name) in [
        (BuiltinFunction::Tuple, "tuple"),
        (BuiltinFunction::ForAll, "for_all"),
        (BuiltinFunction::Exists, "exists"),
    ] {
        let properties = FunctionProperties {
            holds_arguments: true,
            ..FunctionProperties::default()
        };
        builder
            .builtin_function(function, descriptor(name, properties, None))
            .unwrap();
    }
    with_registry(Arc::new(builder.finish(DECLARED).unwrap()), body)
}

fn slot(ctx: &Ctx<'_>, index: u32) -> Expr {
    ctx.slot(index).unwrap()
}

#[test]
fn arguments_reach_and_are_lifted_under_nested_lambdas() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        // a ↦ (b ↦ a + 2·b)
        let body = |a, two_b| ctx.add(a, two_b).unwrap();
        let double = |e| ctx.add(e, e).unwrap();
        let curried = ctx.lambda(1, ctx.lambda(1, body(slot(ctx, 1), double(slot(ctx, 0))))?)?;
        let partial = ctx.apply(curried, &[x])?;
        assert_eq!(partial, ctx.lambda(1, body(x, double(slot(ctx, 0))))?);
        assert_eq!(ctx.apply(partial, &[y])?, body(x, double(y)));
        // A free slot of the argument stays the same variable.
        assert_eq!(
            ctx.apply(curried, &[slot(ctx, 0)])?,
            ctx.lambda(1, body(slot(ctx, 1), double(slot(ctx, 0))))?
        );
        // So does a free slot of the body: one binder is gone around it.
        let outer = ctx.lambda(1, body(slot(ctx, 0), slot(ctx, 1)))?;
        assert_eq!(ctx.apply(outer, &[x])?, body(x, slot(ctx, 0)));
        Ok(())
    });
}

#[test]
fn an_operator_formula_may_return_a_lambda() {
    with_ctx(|ctx| {
        let (g, x) = (sym(ctx, "g"), sym(ctx, "x"));
        // h ↦ (s ↦ h(s + s)), and an outer parameter inside a formula.
        let shifted = |h, s| ctx.apply(h, &[ctx.add(s, s).unwrap()]).unwrap();
        let formula = ctx.lambda(1, ctx.lambda(1, shifted(slot(ctx, 1), slot(ctx, 0)))?)?;
        let operator = ctx.build_operator(None, formula)?;
        let function = ctx.lambda(1, ctx.apply(g, &[slot(ctx, 0)])?)?;
        let image = ctx.apply(operator, &[function])?;
        assert_eq!(ctx.apply(image, &[x])?, shifted(g, x));
        Ok(())
    });
}

#[test]
fn a_quantifier_does_not_capture_an_argument() {
    with_binders(|ctx| {
        let (k, n) = (sym(ctx, "k"), sym(ctx, "n"));
        for quantifier in [BuiltinFunction::ForAll, BuiltinFunction::Exists] {
            let about = |e| {
                let body = ctx.construct_builtin(BuiltinFunction::Tuple, &[e, k])?;
                ctx.construct_builtin(quantifier, &[k, body])
            };
            let lambda = ctx.lambda(1, about(slot(ctx, 0))?)?;
            assert_eq!(ctx.apply(lambda, &[n])?, about(n)?);
            let error = ctx.apply(lambda, &[ctx.add(k, n)?]).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
            // An argument the quantifier does not contain is not captured,
            // nor is one that binds k itself.
            let unused = ctx.lambda(2, about(slot(ctx, 1))?)?;
            assert_eq!(ctx.apply(unused, &[k, n])?, about(n)?);
            assert_eq!(ctx.apply(lambda, &[about(n)?])?, about(about(n)?)?);
        }
        Ok(())
    });
}

#[test]
fn a_shared_body_is_rebuilt_once_and_endless_application_stops() {
    with_binders(|ctx| {
        // 200 levels, each using the one below twice.
        let tower = |bottom| {
            (0..200).try_fold(bottom, |e, _| {
                ctx.construct_builtin(BuiltinFunction::Tuple, &[e, e])
            })
        };
        let x = sym(ctx, "x");
        let lambda = ctx.lambda(1, tower(slot(ctx, 0))?)?;
        assert_eq!(ctx.apply(lambda, &[x])?, tower(x)?);
        // (f ↦ f(f))(f ↦ f(f))
        let itself = ctx.lambda(1, ctx.apply(slot(ctx, 0), &[slot(ctx, 0)])?)?;
        let error = ctx.apply(itself, &[itself]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(error.message.contains("levels deep"));
        Ok(())
    });
}

#[test]
fn a_shared_deferred_value_is_put_in_once() {
    with_binders(|ctx| {
        let x = sym(ctx, "x");
        let tower = |bottom| {
            (0..200).try_fold(bottom, |e, _| {
                ctx.construct_builtin(BuiltinFunction::Tuple, &[e, e])
            })
        };
        let double = |e| {
            ctx.pending(PendingSpec {
                operation: ctx.operation("test.double").unwrap(),
                arguments: vec![Value::Expr(e)],
                settings: Arc::clone(ctx.settings()),
                facts: Facts::default(),
            })
        };
        assert_eq!(ctx.force_tree(tower(double(x)?)?)?, tower(ctx.add(x, x)?)?);
        // A deferred value that uses a parameter is computed on application;
        // any other stays deferred.
        let lambda = ctx.lambda(1, double(slot(ctx, 0))?)?;
        assert_eq!(ctx.apply(lambda, &[x])?, ctx.add(x, x)?);
        let deferred = double(x)?;
        assert_eq!(ctx.apply(ctx.lambda(1, deferred)?, &[x])?, deferred);
        Ok(())
    });
}
