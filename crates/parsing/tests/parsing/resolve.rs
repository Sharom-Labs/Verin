use cedar_kernel::*;

use crate::support::*;

#[test]
fn existing_symbols_are_reused_whatever_their_domain() {
    with_ctx(|ctx| {
        let reals = named(ctx, "Reals", &[]);
        let x = ctx.symbol(
            "x",
            SymbolOptions {
                decorations: Decorations::default(),
                domain: Some(reals),
            },
        )?;
        assert_eq!(parse(ctx, "x"), x);
        assert_eq!(
            ctx.symbol_definition(match ctx.view(parse(ctx, "y"))? {
                NodeView::Symbol(id) => id,
                _ => unreachable!(),
            })?
            .domain,
            None
        );
        Ok(())
    });
}

#[test]
fn reserved_characters_name_registered_values() {
    with_ctx(|ctx| {
        assert_eq!(parse(ctx, "ℝ"), named(ctx, "Reals", &[]));
        let error = parse_error(ctx, "ℂ");
        assert!(matches!(error.kind, ErrorKind::UnknownName { .. }));
        assert!(
            error
                .message
                .contains("'ℂ' means Complexes, which is not available"),
            "{}",
            error.message
        );
        Ok(())
    });
}

#[test]
fn unknown_calls_raise_with_suggestions() {
    with_ctx(|ctx| {
        let error = parse_error(ctx, "1 + sinn(x)");
        let ErrorKind::UnknownName { name, suggestions } = &error.kind else {
            panic!("{:?}", error.kind);
        };
        assert_eq!(name, "sinn");
        assert_eq!(suggestions, &["sin".to_string()]);
        assert!(
            error
                .message
                .contains("there is no function named 'sinn'; did you mean 'sin'? (column 5)"),
            "{}",
            error.message
        );
        Ok(())
    });
}

#[test]
fn a_symbol_called_as_a_function_is_applied() {
    with_ctx(|ctx| {
        let (g, x) = (symbol(ctx, "g"), symbol(ctx, "x"));
        assert_eq!(parse(ctx, "g(x)"), ctx.apply(g, &[x])?);
        Ok(())
    });
}
