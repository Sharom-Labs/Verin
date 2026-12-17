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
