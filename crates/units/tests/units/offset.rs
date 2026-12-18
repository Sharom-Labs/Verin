use verin_kernel::Value;

use crate::support::*;

#[test]
fn celsius_values_are_built_explicitly_in_kelvin() {
    with_ctx(|ctx| {
        let celsius = unit(ctx, "celsius");
        let kelvin = unit(ctx, "K");
        let room = verin_units::temperature_at(ctx, celsius, int(ctx, 20))?;
        assert_eq!(room, ctx.multiply(fraction(ctx, 5863, 20), kelvin)?);
        let change = verin_units::temperature_difference(ctx, celsius, int(ctx, 5))?;
        assert_eq!(
            divide(ctx, change, kelvin).and_then(|ratio| {
                let Value::Expr(reading) = ctx.call_named(
                    "convert_units",
                    &[Value::Expr(ratio), Value::Text("si".into())],
                )?
                else {
                    panic!("expected an expression")
                };
                Ok(reading)
            })?,
            int(ctx, 5)
        );
        // Only offset scales build temperatures this way.
        assert!(verin_units::temperature_at(ctx, kelvin, int(ctx, 20)).is_err());
        Ok(())
    });
}

#[test]
fn arithmetic_on_an_offset_scale_raises() {
    with_ctx(|ctx| {
        let celsius = unit(ctx, "celsius");
        let error = ctx.multiply(int(ctx, 20), celsius).unwrap_err();
        assert!(error.message.contains("celsius.at(20)"));
        assert!(ctx.add(celsius, unit(ctx, "K")).is_err());
        Ok(())
    });
}
