use std::sync::Arc;

use cedar_kernel::*;

use crate::support::*;

#[test]
fn one_name_means_one_symbol() {
    with_ctx(|ctx| {
        assert_eq!(sym(ctx, "x"), sym(ctx, "x"));
        let real = ctx.symbol("Reals", SymbolOptions::default())?; // stand-in set expression
        let err = ctx
            .symbol(
                "x",
                SymbolOptions {
                    domain: Some(real),
                    ..SymbolOptions::default()
                },
            )
            .unwrap_err();
        assert!(matches!(err.kind, ErrorKind::NameConflict { .. }));
        Ok(())
    });
}

#[test]
fn decorations_are_part_of_identity() {
    with_ctx(|ctx| {
        let hat = SymbolOptions {
            decorations: Decorations {
                over: vec![Mark::Hat],
                ..Decorations::default()
            },
            domain: None,
        };
        assert_ne!(ctx.symbol("x", hat)?, sym(ctx, "x"));
        Ok(())
    });
}

#[test]
fn fresh_symbols_derive_identity_from_their_origin() {
    with_ctx(|ctx| {
        let a = ctx.fresh_symbol(0, SymbolOptions::default())?;
        assert_eq!(a, ctx.fresh_symbol(0, SymbolOptions::default())?);
        assert_ne!(a, ctx.fresh_symbol(1, SymbolOptions::default())?);
        Ok(())
    });
}

/// Returns a fresh symbol, as an operation that introduces a variable would.
fn introduce(ctx: &Ctx<'_>, _args: &[Value]) -> Result<Value, Error> {
    Ok(Value::Expr(ctx.fresh_symbol(0, SymbolOptions::default())?))
}

#[test]
fn fresh_symbols_depend_on_the_call_that_made_them() {
    let mut b = builder();
    b.operation("test.introduce", introduce).unwrap();
    let registry = Arc::new(b.finish(&declared_with(&["test.introduce"])).unwrap());
    with_registry(registry, |ctx| {
        let (x, y) = (Value::Expr(sym(ctx, "x")), Value::Expr(sym(ctx, "y")));
        let first = ctx.call_named("test.introduce", std::slice::from_ref(&x))?;
        assert_eq!(
            ctx.call_named("test.introduce", std::slice::from_ref(&x))?,
            first
        );
        assert_ne!(ctx.call_named("test.introduce", &[y])?, first);
        let top_level = ctx.fresh_symbol(0, SymbolOptions::default())?;
        assert_ne!(Value::Expr(top_level), first);
        Ok(())
    });
}

#[test]
fn a_symbol_reports_its_definition() {
    with_ctx(|ctx| {
        let set = sym(ctx, "S");
        let options = SymbolOptions {
            decorations: Decorations {
                primes: 2,
                ..Decorations::default()
            },
            domain: Some(set),
        };
        let t = ctx.symbol("t", options)?;
        let NodeView::Symbol(id) = ctx.view(t)? else {
            panic!("expected a symbol")
        };
        let definition = ctx.symbol_definition(id)?;
        assert_eq!((definition.name, definition.decorations.primes), ("t", 2));
        assert_eq!((definition.domain, definition.fresh), (Some(set), None));
        // A declared domain is kept for the sets crate to interpret.
        assert_eq!(ctx.facts(t)?.domain.custom, Some(set));
        Ok(())
    });
}
