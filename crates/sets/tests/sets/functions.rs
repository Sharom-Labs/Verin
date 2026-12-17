use cedar_kernel::*;

use crate::support::*;

fn functions(ctx: &Ctx<'_>, codomain: Expr, arity: Option<i64>) -> Result<Expr, Error> {
    let arity = match arity {
        Some(n) => int(ctx, n),
        None => ctx.construct_builtin(BuiltinFunction::Tuple, &[])?,
    };
    let function = ctx.registry().function("Functions").unwrap();
    ctx.construct(function, &[codomain, arity])
}

#[test]
fn calls_have_the_codomain_facts() {
    with_ctx(|ctx| {
        let t = ctx.symbol("t", SymbolOptions::default())?;
        let space = functions(ctx, set(ctx, "PositiveReals"), Some(1))?;
        let q = member(ctx, "q", space)?;
        // The function itself is not a number.
        assert!(!has(ctx, q, FactBits::SCALAR));
        let call = ctx.apply(q, &[t])?;
        assert!(has(ctx, call, FactBits::POSITIVE | FactBits::SCALAR));
        assert!(in_set(ctx, call, StandardDomain::REALS));
        // The default codomain: a finite complex number, so q(t) - q(t) is 0.
        let any = functions(ctx, set(ctx, "Complexes"), None)?;
        let p = member(ctx, "p", any)?;
        let call = ctx.apply(p, &[t, t])?;
        assert!(has(ctx, call, FactBits::SCALAR));
        assert!(in_set(ctx, call, StandardDomain::COMPLEXES));
        assert!(!in_set(ctx, call, StandardDomain::REALS));
        Ok(())
    });
}

#[test]
fn a_declared_arity_is_enforced() {
    with_ctx(|ctx| {
        let t = ctx.symbol("t", SymbolOptions::default())?;
        let q = member(ctx, "q", functions(ctx, set(ctx, "Reals"), Some(1))?)?;
        let error = ctx.apply(q, &[t, t]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(error.message.contains("'q' takes 1 argument"));
        Ok(())
    });
}

#[test]
fn function_spaces_check_their_arguments() {
    with_ctx(|ctx| {
        let x = ctx.symbol("x", SymbolOptions::default())?;
        for (codomain, arity) in [(x, Some(1)), (set(ctx, "Reals"), Some(-1))] {
            let error = functions(ctx, codomain, arity).unwrap_err();
            assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        }
        let error = functions(ctx, set(ctx, "Reals"), None)
            .and_then(|_| {
                let function = ctx.registry().function("Functions").unwrap();
                ctx.construct(function, &[set(ctx, "Reals"), x])
            })
            .unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}

#[test]
fn a_function_and_a_symbol_share_names() {
    with_ctx(|ctx| {
        let space = functions(ctx, set(ctx, "Complexes"), None)?;
        let q = member(ctx, "q", space)?;
        assert_eq!(member(ctx, "q", space)?, q);
        let error = ctx.symbol("q", SymbolOptions::default()).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::NameConflict { .. }));
        Ok(())
    });
}

#[test]
fn applications_of_plain_symbols_have_no_facts() {
    with_ctx(|ctx| {
        let f = ctx.symbol("f", SymbolOptions::default())?;
        let t = ctx.symbol("t", SymbolOptions::default())?;
        assert!(!has(ctx, ctx.apply(f, &[t])?, FactBits::SCALAR));
        Ok(())
    });
}
