use super::*;

#[test]
fn zero_and_unit_bases() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let zero = integer(ctx, 0);
        let one = integer(ctx, 1);
        let z = symbol(ctx, "z");
        assert_eq!(ctx.power(zero, zero)?, one);
        assert_eq!(ctx.power(z, zero)?, one);
        for exponent in [integer(ctx, -1), fraction(ctx, -1, 3)] {
            assert!(matches!(
                ctx.power(zero, exponent).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        assert_eq!(ctx.power(zero, fraction(ctx, 1, 2))?, zero);
        assert_eq!(ctx.power(one, z)?, one);
        assert_eq!(ctx.power(integer(ctx, -3), zero)?, one);
        assert_eq!(
            arguments(ctx, ctx.power(zero, z)?, BuiltinFunction::Power),
            &[zero, z]
        );
        Ok(())
    });
}

#[test]
fn principal_square_root_needs_a_nonnegative_base() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let two = integer(ctx, 2);
        let half = fraction(ctx, 1, 2);
        let square = ctx.power(x, two)?;
        assert_eq!(
            arguments(ctx, ctx.power(square, half)?, BuiltinFunction::Power),
            &[square, half]
        );
        let positive = ctx.add(ctx.power(two, half)?, integer(ctx, 1))?;
        assert_eq!(ctx.power(ctx.power(positive, two)?, half)?, positive);
        assert_eq!(
            ctx.power(ctx.power(integer(ctx, -3), two)?, half)?,
            integer(ctx, 3)
        );
        // Positive base alone does not prevent wrapping when x is complex.
        let inner = ctx.power(two, x)?;
        assert_eq!(
            arguments(ctx, ctx.power(inner, half)?, BuiltinFunction::Power),
            &[inner, half]
        );
        Ok(())
    });
}

#[test]
fn integer_outer_power_distributes_but_square_root_does_not() {
    let _test = verin_test_support::start();
    with_context(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let product = ctx.multiply(x, y)?;
        for exponent in [integer(ctx, 3), integer(ctx, -2)] {
            assert_eq!(
                ctx.power(product, exponent)?,
                ctx.multiply(ctx.power(x, exponent)?, ctx.power(y, exponent)?)?
            );
        }
        let half = fraction(ctx, 1, 2);
        assert_eq!(
            arguments(ctx, ctx.power(product, half)?, BuiltinFunction::Power),
            &[product, half]
        );
        Ok(())
    });
}

#[test]
fn real_alone_is_insufficient_but_a_real_square_is_nonnegative() {
    let _test = verin_test_support::start();
    // A registered real-valued function supplies the domain without a sets crate.
    let mut builder = RegistryBuilder::new();
    verin_core_functions::register(&mut builder).unwrap();
    let real = builder
        .function(FunctionDescriptor {
            name: "real_part".into(),
            arity: Some(1),
            decorations: Decorations::default(),
            properties: FunctionProperties::default(),
            construct: None,
            facts: Some(|_, _, _| Facts {
                domain: DomainFact {
                    standard: StandardDomain(StandardDomain::REALS),
                    ..DomainFact::default()
                },
                bits: FactBits(FactBits::SCALAR),
                slots: vec![],
            }),
        })
        .unwrap();
    let workspace = Workspace::new(Arc::new(builder.finish(&[]).unwrap()));
    workspace
        .run(
            Arc::new(Settings::default()),
            &Run::unlimited(),
            |ctx| -> Result<(), Error> {
                let t = ctx.construct(real, &[symbol(ctx, "x")])?;
                let two = integer(ctx, 2);
                let half = fraction(ctx, 1, 2);
                let square = ctx.power(t, two)?;
                assert!(ctx.facts(square)?.bits.contains(FactBits::NONNEGATIVE));
                assert_eq!(
                    arguments(ctx, ctx.power(square, half)?, BuiltinFunction::Power),
                    &[square, half]
                );
                let nonnegative = ctx.add(
                    square,
                    ctx.power(ctx.construct(real, &[symbol(ctx, "y")])?, two)?,
                )?;
                assert_eq!(ctx.power(ctx.power(nonnegative, two)?, half)?, nonnegative);
                Ok(())
            },
        )
        .unwrap();
}
