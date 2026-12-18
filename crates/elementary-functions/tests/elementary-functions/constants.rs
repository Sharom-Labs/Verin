use super::*;

#[test]
fn imaginary_unit_is_the_principal_square_root_of_minus_one() {
    with_ctx(|ctx| {
        let half = fraction(ctx, 1, 2);
        assert_eq!(i(ctx), ctx.power(int(ctx, -1), half)?);
        // Core arithmetic then knows i² = -1.
        assert_eq!(ctx.multiply(i(ctx), i(ctx))?, int(ctx, -1));
        Ok(())
    })
}

#[test]
fn pi_and_e_are_positive_reals() {
    with_ctx(|ctx| {
        for name in ["pi", "E"] {
            let facts = ctx.facts(constant(ctx, name))?;
            assert!(facts.domain.standard.contains(StandardDomain::REALS));
            assert!(facts.bits.contains(FactBits::POSITIVE));
            assert!(facts.bits.contains(FactBits::NONZERO));
        }
        // So core arithmetic may merge their powers (π² · π⁻¹ = π), and,
        // as constants are total, cancel them: π · π⁻¹ = 1.
        let pi = pi(ctx);
        let square = ctx.power(pi, int(ctx, 2))?;
        let inverse = ctx.power(pi, int(ctx, -1))?;
        assert_eq!(ctx.multiply(square, inverse)?, pi);
        assert_eq!(ctx.multiply(pi, inverse)?, int(ctx, 1));
        Ok(())
    })
}

#[test]
fn constants_are_found_by_exact_name_only() {
    with_ctx(|ctx| {
        let registry = ctx.registry();
        for name in ["pi", "E", "I", "exp", "log", "sin", "cos", "tan", "sqrt"] {
            assert!(registry.function(name).is_some(), "{name}");
        }
        for name in ["Pi", "e", "i", "ln", "Sqrt"] {
            assert!(registry.function(name).is_none(), "{name}");
        }
        assert!(
            registry
                .suggest_function("sine")
                .contains(&"sin".to_string())
        );
        Ok(())
    })
}

#[test]
fn constants_print_and_parse() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let three_plus_four_i = ctx.add(int(ctx, 3), ctx.multiply(int(ctx, 4), i(ctx))?)?;
        for (e, text) in [
            (pi(ctx), "π"),
            (constant(ctx, "E"), "ℯ"),
            (i(ctx), "ⅈ"),
            (three_plus_four_i, "4·ⅈ + 3"),
            (ctx.power(constant(ctx, "E"), x)?, "exp(x)"),
            (ctx.power(i(ctx), int(ctx, -1))?, "-ⅈ"),
            (sqrt(ctx, x), "√x"),
            (pi_times(ctx, 1, 7), "π/7"),
        ] {
            assert_eq!(line(ctx, e), text);
            assert_eq!(parse(ctx, text), e, "{text}");
        }
        // The names parse too, so `3 + 4*I` is exact.
        assert_eq!(parse(ctx, "3 + 4*I"), parse(ctx, "4·ⅈ + 3"));
        assert_eq!(parse(ctx, "pi"), pi(ctx));
        assert_eq!(parse(ctx, "E"), constant(ctx, "E"));
        // `E^u` is `exp(u)` (`Verin.Rules.eulerPower`), however it is written.
        for text in ["ℯ^x", "E^x", "E**x"] {
            assert_eq!(parse(ctx, text), parse(ctx, "exp(x)"), "{text}");
        }
        assert_eq!(parse(ctx, "sqrt(x)"), sqrt(ctx, x));
        // `e` and `i` stay ordinary symbols.
        assert_eq!(parse(ctx, "e"), symbol(ctx, "e"));
        Ok(())
    })
}

#[test]
fn functions_print_and_parse() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        for function in [
            BuiltinFunction::Exp,
            BuiltinFunction::Log,
            BuiltinFunction::Sin,
            BuiltinFunction::Cos,
            BuiltinFunction::Tan,
        ] {
            let e = call(ctx, function, x)?;
            let text = line(ctx, e);
            assert_eq!(parse(ctx, &text), e, "{text}");
        }
        let e = ctx.add(
            call(ctx, BuiltinFunction::Sin, x)?,
            call(ctx, BuiltinFunction::Cos, pi_times(ctx, 2, 5))?,
        )?;
        assert_eq!(line(ctx, e), "cos(2·π/5) + sin(x)");
        assert_eq!(parse(ctx, &line(ctx, e)), e);
        Ok(())
    })
}
