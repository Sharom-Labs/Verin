use cedar_kernel::*;

use crate::support::*;

fn verdict(ctx: &Ctx<'_>, value: Expr, target: Expr, result: Expr) -> EvidenceLevel {
    let operation = ctx.operation("convert_units").unwrap();
    let checkers = ctx.registry().checkers(operation);
    assert_eq!(checkers.len(), 1);
    let inputs = [Value::Expr(value), Value::Expr(target)];
    checkers[0](ctx, &inputs, &Value::Expr(result)).unwrap()
}

#[test]
fn conversions_are_proved_exactly() {
    with_ctx(|ctx| {
        let (km, m, s) = (unit(ctx, "km"), unit(ctx, "m"), unit(ctx, "s"));
        let value = divide(
            ctx,
            ctx.multiply(int(ctx, 36), km)?,
            ctx.multiply(int(ctx, 3600), s)?,
        )?;
        let target = divide(ctx, m, s)?;
        let result = cedar_units::convert_units(ctx, value, target)?;
        assert_eq!(
            verdict(ctx, value, target, result),
            EvidenceLevel::CedarProved
        );
        let degree = unit(ctx, "degree");
        let rad = unit(ctx, "rad");
        let result = cedar_units::convert_units(ctx, degree, rad)?;
        assert_eq!(
            verdict(ctx, degree, rad, result),
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn a_wrong_coefficient_is_refuted() {
    with_ctx(|ctx| {
        let (kg, g) = (unit(ctx, "kg"), unit(ctx, "g"));
        let wrong = ctx.multiply(int(ctx, 999), g)?;
        assert_eq!(verdict(ctx, kg, g, wrong), EvidenceLevel::Failed);
        let mass = quantity(ctx, "m", "mass")?;
        let result = cedar_units::convert_units(ctx, mass, g)?;
        assert_eq!(verdict(ctx, mass, g, result), EvidenceLevel::CedarProved);
        Ok(())
    });
}
