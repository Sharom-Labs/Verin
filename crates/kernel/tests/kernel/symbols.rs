use std::sync::Arc;

use verin_kernel::*;

use crate::support::*;

#[test]
fn the_workspace_symbol_snapshot_includes_unreferenced_definitions_in_canonical_order() {
    with_ctx(|ctx| {
        let z = sym(ctx, "z");
        let fresh = ctx.fresh_symbol(1, SymbolOptions::default())?;
        let a = sym(ctx, "a");
        let before = ctx.workspace_symbols();
        assert_eq!(before, vec![a, z, fresh]);
        let b = sym(ctx, "b");
        assert_eq!(before, vec![a, z, fresh]);
        assert_eq!(ctx.workspace_symbols(), vec![a, b, z, fresh]);
        Ok(())
    });
}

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

#[test]
fn symbols_apart_differ_by_their_parts() {
    with_ctx(|ctx| {
        let (s, t) = (sym(ctx, "S"), sym(ctx, "T"));
        let apart = |parts: &[Expr]| {
            let options = SymbolOptions {
                domain: parts.first().copied(),
                ..SymbolOptions::default()
            };
            ctx.fresh_symbol_apart(parts, 0, options)
        };
        let symbols = [
            apart(&[])?,
            apart(&[s])?,
            apart(&[t])?,
            ctx.fresh_symbol(0, SymbolOptions::default())?,
        ];
        for (i, a) in symbols.iter().enumerate() {
            assert!(!symbols[i + 1..].contains(a));
        }
        assert_eq!(apart(&[s])?, symbols[1]);
        Ok(())
    });
}

#[test]
fn a_content_digest_follows_the_structure_alone() {
    let digests = |names: [&str; 3]| {
        with_ctx(|ctx| {
            // Created in another order, so under other handles.
            for name in names {
                sym(ctx, name);
            }
            let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
            let sum = ctx.add(x, y)?;
            let parts = [x, y, sum, ctx.power(sum, int(ctx, 2))?, int(ctx, 2)];
            parts
                .into_iter()
                .map(|e| ctx.content_digest(e))
                .collect::<Result<Vec<_>, Error>>()
        })
    };
    let first = digests(["x", "y", "z"]);
    assert_eq!(first, digests(["z", "y", "x"]));
    for (i, digest) in first.iter().enumerate() {
        assert!(!first[i + 1..].contains(digest));
    }
}

#[test]
fn a_content_digest_says_which_part_is_where() {
    with_ctx(|ctx| {
        let (x, y) = (sym(ctx, "x"), sym(ctx, "y"));
        let (xy, yx) = (ctx.power(x, y)?, ctx.power(y, x)?);
        // The same parts in the same order, apart from which one is meant.
        let towers = [
            ctx.power(xy, x)?,
            ctx.power(xy, y)?,
            ctx.power(x, xy)?,
            ctx.power(y, xy)?,
            ctx.power(yx, x)?,
            ctx.power(yx, y)?,
            ctx.power(xy, yx)?,
            ctx.power(yx, xy)?,
            ctx.power(xy, xy)?,
        ];
        let digests: Vec<u128> = towers
            .iter()
            .map(|&e| ctx.content_digest(e))
            .collect::<Result<_, Error>>()?;
        for (i, digest) in digests.iter().enumerate() {
            assert!(!digests[i + 1..].contains(digest));
        }
        Ok(())
    });
}

#[test]
fn a_content_digest_visits_shared_parts_once() {
    with_ctx(|ctx| {
        // As a tree, this has 2^60 leaves.
        let mut e = sym(ctx, "x");
        for _ in 0..60 {
            e = ctx.power(e, e)?;
        }
        assert_eq!(ctx.content_digest(e)?, ctx.content_digest(e)?);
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

/// Domain-facts hook: members of the nullary `Positives` are positive
/// scalars; anything else is not a set.
fn positives_hook(ctx: &Ctx<'_>, set: Expr) -> Result<Facts, Error> {
    match ctx.view(set)? {
        NodeView::Call { function, .. }
            if Some(function) == ctx.registry().function("Positives") =>
        {
            Ok(Facts {
                bits: FactBits(FactBits::POSITIVE | FactBits::NONZERO | FactBits::SCALAR),
                ..Facts::default()
            })
        }
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "domain".into(),
            },
            "not a set",
        )),
    }
}

fn with_domain_hook() -> Arc<Registry> {
    let mut b = builder();
    b.function(descriptor("Positives", FunctionProperties::default(), None))
        .unwrap();
    b.domain_facts(positives_hook).unwrap();
    assert_eq!(
        b.domain_facts(positives_hook),
        Err(RegistrationError::DuplicateDomainFacts)
    );
    Arc::new(b.finish(DECLARED).unwrap())
}

#[test]
fn a_registered_hook_turns_a_declared_domain_into_facts() {
    with_registry(with_domain_hook(), |ctx| {
        let positives = ctx.construct(ctx.registry().function("Positives").unwrap(), &[])?;
        let domain = |set| SymbolOptions {
            domain: Some(set),
            ..SymbolOptions::default()
        };
        let t = ctx.symbol("t", domain(positives))?;
        let facts = ctx.facts(t)?;
        assert!(facts.bits.contains(FactBits::POSITIVE));
        assert_eq!(facts.domain.custom, Some(positives));
        assert_eq!(
            ctx.domain_facts(positives)?.map(|f| f.bits),
            Some(facts.bits)
        );
        // A domain the hook rejects defines nothing, so the name stays free.
        let error = ctx.symbol("u", domain(int(ctx, 3))).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        assert!(ctx.symbol("u", domain(positives)).is_ok());
        Ok(())
    });
}

/// Applications of a symbol named `f` are positive scalars; `f` takes one
/// argument.
fn application_hook(ctx: &Ctx<'_>, head: Expr, arguments: &[Expr]) -> Result<Facts, Error> {
    let NodeView::Symbol(id) = ctx.view(head)? else {
        return Ok(Facts::default());
    };
    if ctx.symbol_definition(id)?.name != "f" {
        return Ok(Facts::default());
    }
    if arguments.len() != 1 {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "arguments".into(),
            },
            "f takes one argument",
        ));
    }
    Ok(Facts {
        bits: FactBits(FactBits::POSITIVE | FactBits::SCALAR),
        ..Facts::default()
    })
}

#[test]
fn a_registered_hook_gives_applications_their_facts() {
    let mut b = builder();
    b.application_facts(application_hook).unwrap();
    assert_eq!(
        b.application_facts(application_hook),
        Err(RegistrationError::DuplicateApplicationFacts)
    );
    let registry = Arc::new(b.finish(DECLARED).unwrap());
    let plain = Arc::new(builder().finish(DECLARED).unwrap());
    assert_ne!(registry.fingerprint(), plain.fingerprint());
    with_registry(registry, |ctx| {
        let f = ctx.symbol("f", SymbolOptions::default())?;
        let g = ctx.symbol("g", SymbolOptions::default())?;
        let t = ctx.symbol("t", SymbolOptions::default())?;
        let call = ctx.apply(f, &[t])?;
        assert!(ctx.facts(call)?.bits.contains(FactBits::POSITIVE));
        assert!(
            !ctx.facts(ctx.apply(g, &[t])?)?
                .bits
                .contains(FactBits::SCALAR)
        );
        let error = ctx.apply(f, &[t, t]).unwrap_err();
        assert!(matches!(error.kind, ErrorKind::InvalidArgument { .. }));
        Ok(())
    });
}
