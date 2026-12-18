use verin_kernel::*;

use crate::support::*;

#[test]
fn adding_different_dimensions_raises() {
    with_ctx(|ctx| {
        let (kg, m) = (unit(ctx, "kg"), unit(ctx, "m"));
        let error = ctx.add(kg, m).unwrap_err();
        assert!(is_dimension_error(&error), "{error:?}");
        assert!(error.message.contains("L and M"), "{}", error.message);
        // A number is dimensionless, and so is a symbol without quantity=.
        assert!(is_dimension_error(&ctx.add(kg, int(ctx, 1)).unwrap_err()));
        let x = ctx.symbol("x", SymbolOptions::default())?;
        assert!(ctx.add(ctx.multiply(x, m)?, x).is_err());
        Ok(())
    });
}

#[test]
fn like_quantities_combine_and_dimensions_follow_products() {
    with_ctx(|ctx| {
        let (kg, m, s) = (unit(ctx, "kg"), unit(ctx, "m"), unit(ctx, "s"));
        let three = ctx.multiply(int(ctx, 3), kg)?;
        let two = ctx.multiply(int(ctx, 2), kg)?;
        assert_eq!(ctx.add(three, two)?, ctx.multiply(int(ctx, 5), kg)?);
        let newton = product(ctx, &[kg, m, ctx.power(s, int(ctx, -2))?])?;
        assert_eq!(
            dimension(ctx, newton),
            Some(dimension_from([1, 1, -2, 0, 0, 0, 0]))
        );
        // A quotient of like units is dimensionless but still has units.
        let ratio = divide(ctx, m, unit(ctx, "km"))?;
        assert_eq!(dimension(ctx, ratio), Some(dimension_from([0; 7])));
        assert_eq!(divide(ctx, kg, kg)?, int(ctx, 1));
        Ok(())
    });
}

#[test]
fn unit_free_expressions_carry_no_dimension() {
    with_ctx(|ctx| {
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let e = ctx.add(ctx.power(x, int(ctx, 2))?, int(ctx, 1))?;
        assert_eq!(dimension(ctx, e), None);
        assert!(ctx.facts(e)?.slots.is_empty());
        Ok(())
    });
}

#[test]
fn functions_take_dimensionless_arguments() {
    with_ctx(|ctx| {
        let m = unit(ctx, "m");
        let error = ctx
            .construct_builtin(BuiltinFunction::Sin, &[m])
            .unwrap_err();
        assert!(error.message.contains("sin takes a dimensionless argument"));
        let ratio = divide(ctx, m, unit(ctx, "km"))?;
        assert!(
            ctx.construct_builtin(BuiltinFunction::Exp, &[ratio])
                .is_ok()
        );
        Ok(())
    });
}

#[test]
fn magnitudes_keep_their_dimension() {
    with_ctx(|ctx| {
        let x = quantity(ctx, "x", "length")?;
        let magnitude = ctx.construct_builtin(BuiltinFunction::Magnitude, &[x])?;
        assert_eq!(dimension(ctx, magnitude), dimension(ctx, x));
        Ok(())
    });
}

#[test]
fn powers_of_quantities_need_rational_exponents() {
    with_ctx(|ctx| {
        let m = unit(ctx, "m");
        let n = ctx.symbol("n", SymbolOptions::default())?;
        assert!(is_dimension_error(&ctx.power(m, n).unwrap_err()));
        assert!(is_dimension_error(&ctx.power(int(ctx, 2), m).unwrap_err()));
        let area = ctx.power(m, int(ctx, 2))?;
        let side = ctx.power(area, fraction(ctx, 1, 2))?;
        assert_eq!(side, m);
        let root = ctx.power(m, fraction(ctx, 3, 2))?;
        assert_eq!(
            dimension(ctx, root),
            verin_units::Dimension::base(0).power(3, 2)
        );
        Ok(())
    });
}

#[test]
fn relations_compare_like_dimensions_and_zero() {
    with_ctx(|ctx| {
        let mass = quantity(ctx, "m", "mass")?;
        assert!(
            ctx.construct_builtin(BuiltinFunction::Greater, &[mass, int(ctx, 0)])
                .is_ok()
        );
        let kg = unit(ctx, "kg");
        let less = ctx.construct_builtin(BuiltinFunction::Less, &[mass, kg])?;
        assert_eq!(dimension(ctx, less), None);
        let error = ctx
            .construct_builtin(BuiltinFunction::Equal, &[mass, unit(ctx, "m")])
            .unwrap_err();
        assert!(is_dimension_error(&error));
        Ok(())
    });
}

#[test]
fn quantity_symbols_add_only_to_their_own_dimension() {
    with_ctx(|ctx| {
        let mass = quantity(ctx, "m", "mass")?;
        let grams = ctx.multiply(int(ctx, 3), unit(ctx, "g"))?;
        let sum = ctx.add(mass, grams)?;
        assert_eq!(dimension(ctx, sum), dimension(ctx, mass));
        assert!(ctx.add(mass, unit(ctx, "s")).is_err());
        Ok(())
    });
}
