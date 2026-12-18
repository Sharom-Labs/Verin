use super::*;

fn guarded(ctx: &Ctx<'_>, expression: Expr, expected: Expr, base: Expr) {
    let NodeView::Guarded { value, conditions } = ctx.view(expression).unwrap() else {
        panic!("lost condition")
    };
    assert_eq!(value, expected);
    assert_eq!(conditions.len(), 1);
    assert_eq!(
        arguments(ctx, conditions[0], BuiltinFunction::NotEqual),
        &[base, integer(ctx, 0)]
    );
}

#[test]
fn cancelling_negative_exponents_preserves_the_pole() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let one = integer(ctx, 1);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        guarded(ctx, ctx.multiply(x, inverse)?, one, x);
        let a = symbol(ctx, "a");
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, a)?, inverse)?,
            ctx.power(x, ctx.add(a, integer(ctx, -1))?)?,
            x,
        );
        guarded(ctx, ctx.power(inverse, integer(ctx, 0))?, one, x);
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, integer(ctx, 2))?, inverse)?,
            x,
            x,
        );
        guarded(ctx, ctx.power(inverse, integer(ctx, -1))?, x, x);
        guarded(
            ctx,
            ctx.multiply(ctx.power(x, fraction(ctx, -1, 2))?, x)?,
            ctx.power(x, fraction(ctx, 1, 2))?,
            x,
        );
        Ok(())
    });
}

#[test]
fn dropping_subtrees_keeps_nested_domains() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let one = integer(ctx, 1);
        let zero = integer(ctx, 0);
        let inverse = ctx.power(x, integer(ctx, -1))?;
        guarded(ctx, ctx.multiply(zero, ctx.add(one, inverse)?)?, zero, x);
        guarded(
            ctx,
            ctx.add(inverse, ctx.multiply(integer(ctx, -1), inverse)?)?,
            zero,
            x,
        );
        guarded(ctx, ctx.power(one, inverse)?, one, x);
        let unknown = ctx.power(x, symbol(ctx, "a"))?;
        assert!(
            arguments(ctx, ctx.multiply(zero, unknown)?, BuiltinFunction::Multiply)
                .contains(&unknown)
        );
        Ok(())
    });
}

/// Core functions plus two unary complex functions: `total` carries the
/// `TOTAL` property (defined wherever its argument is, as `exp`), `partial`
/// doesn't (as `log`); `nonzero` is total and never zero (as `exp` too).
fn with_functions(body: fn(&Ctx<'_>, [FunctionId; 3]) -> Result<(), Error>) {
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    let key = builder.property_key(verin_core_functions::TOTAL);
    let mut ids = Vec::new();
    for (name, total, bits) in [
        ("total", true, FactBits::SCALAR),
        ("partial", false, FactBits::SCALAR),
        ("nonzero", true, FactBits::SCALAR | FactBits::NONZERO),
    ] {
        let facts: FactsRule = match bits == FactBits::SCALAR {
            true => |_, _, _| complex_facts(FactBits::SCALAR),
            false => |_, _, _| complex_facts(FactBits::SCALAR | FactBits::NONZERO),
        };
        let id = builder
            .function(FunctionDescriptor {
                name: name.into(),
                arity: Some(1),
                decorations: Decorations::default(),
                properties: FunctionProperties::default(),
                construct: None,
                facts: Some(facts),
            })
            .unwrap();
        if total {
            builder
                .function_property(id, key, PropertyValue::Flag(true))
                .unwrap();
        }
        ids.push(id);
    }
    let workspace = Workspace::new(Arc::new(builder.finish(&[]).unwrap()));
    workspace
        .run(Arc::new(Settings::default()), &Run::unlimited(), |ctx| {
            body(ctx, [ids[0], ids[1], ids[2]])
        })
        .unwrap();
}

fn complex_facts(bits: u32) -> Facts {
    Facts {
        domain: DomainFact {
            standard: StandardDomain(StandardDomain::COMPLEXES),
            ..DomainFact::default()
        },
        bits: FactBits(bits),
        slots: vec![],
    }
}

#[test]
fn a_total_call_drops_like_a_symbol() {
    let _test = verin_test_support::start();
    with_functions(|ctx, [total, partial, nonzero]| {
        let x = symbol(ctx, "x");
        let (zero, one, minus_one) = (integer(ctx, 0), integer(ctx, 1), integer(ctx, -1));
        let u = ctx.construct(total, &[x])?;
        // u·u⁻¹ is 1 where u⁻¹ is defined; u⁰ and 0·u need nothing.
        guarded(ctx, ctx.multiply(u, ctx.power(u, minus_one)?)?, one, u);
        assert_eq!(ctx.power(u, zero)?, one);
        assert_eq!(ctx.multiply(zero, u)?, zero);
        assert_eq!(ctx.add(u, ctx.multiply(minus_one, u)?)?, zero);
        // Its argument's own requirements stay.
        let inverse = ctx.power(x, minus_one)?;
        guarded(
            ctx,
            ctx.power(ctx.construct(total, &[inverse])?, zero)?,
            one,
            x,
        );
        // Facts that prove u ≠ 0 need no guard: exp(z)·exp(z)⁻¹ is 1.
        let v = ctx.construct(nonzero, &[x])?;
        assert_eq!(ctx.multiply(v, ctx.power(v, minus_one)?)?, one);
        let a = symbol(ctx, "a");
        let product = ctx.multiply(ctx.power(v, a)?, ctx.power(v, ctx.multiply(minus_one, a)?)?)?;
        assert_eq!(product, one);
        // A call whose definedness is unknown is never dropped.
        let p = ctx.construct(partial, &[x])?;
        assert_eq!(
            arguments(ctx, ctx.power(p, zero)?, BuiltinFunction::Power),
            &[p, zero]
        );
        assert!(arguments(ctx, ctx.multiply(zero, p)?, BuiltinFunction::Multiply).contains(&p));
        Ok(())
    });
}
