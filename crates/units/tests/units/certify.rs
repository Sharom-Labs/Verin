use verin_kernel::*;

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
        let result = verin_units::convert_units(ctx, value, target)?;
        assert_eq!(
            verdict(ctx, value, target, result),
            EvidenceLevel::VerinProved
        );
        let degree = unit(ctx, "degree");
        let rad = unit(ctx, "rad");
        let result = verin_units::convert_units(ctx, degree, rad)?;
        assert_eq!(
            verdict(ctx, degree, rad, result),
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn zero_is_proved_in_every_unit() {
    with_ctx(|ctx| {
        let (km, m, zero) = (unit(ctx, "km"), unit(ctx, "m"), int(ctx, 0));
        for target in [km, m] {
            let result = verin_units::convert_units(ctx, zero, target)?;
            assert_eq!(
                verdict(ctx, zero, target, result),
                EvidenceLevel::VerinProved
            );
            assert_ne!(verdict(ctx, m, target, zero), EvidenceLevel::VerinProved);
        }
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
        let result = verin_units::convert_units(ctx, mass, g)?;
        assert_eq!(verdict(ctx, mass, g, result), EvidenceLevel::VerinProved);
        Ok(())
    });
}

/// B4 in docs/design/checker-extraction.md: fractional powers do not
/// distribute over values that may be negative.
#[test]
fn fractional_powers_of_signed_values_are_not_proved() {
    with_ctx(|ctx| {
        let (km, m) = (unit(ctx, "km"), unit(ctx, "m"));
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let y = ctx.symbol("y", SymbolOptions::default())?;
        let half = ctx.rational(Rational::new(
            Integer::from_i64(1),
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        // sqrt(x^2)*km -> 1000*x*m is false for negative x.
        let root = ctx.power(ctx.power(x, int(ctx, 2))?, half)?;
        let value = ctx.multiply(root, km)?;
        let wrong = ctx.multiply(ctx.multiply(int(ctx, 1000), x)?, m)?;
        assert_ne!(verdict(ctx, value, m, wrong), EvidenceLevel::VerinProved);
        // sqrt(x*y)*m -> sqrt(x)*sqrt(y)*m is false at x = y = -1.
        let value = ctx.multiply(ctx.power(ctx.multiply(x, y)?, half)?, m)?;
        let split = ctx.multiply(ctx.multiply(ctx.power(x, half)?, ctx.power(y, half)?)?, m)?;
        assert_ne!(verdict(ctx, value, m, split), EvidenceLevel::VerinProved);
        Ok(())
    });
}

/// R4 in docs/design/checker-extraction.md: the result must be a
/// coefficient free of units times the target, not just equal.
#[test]
fn a_result_not_in_the_target_unit_is_not_proved() {
    with_ctx(|ctx| {
        let (km, m) = (unit(ctx, "km"), unit(ctx, "m"));
        assert_ne!(verdict(ctx, km, m, km), EvidenceLevel::VerinProved);
        let squared = divide(ctx, ctx.power(km, int(ctx, 2))?, m)?;
        let odd = ctx.multiply(fraction(ctx, 1, 1000), squared)?;
        assert_ne!(verdict(ctx, km, m, odd), EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn fractional_powers_of_nonnegative_quantities_keep_exact_evidence() {
    with_ctx(|ctx| {
        let (km, m) = (unit(ctx, "km"), unit(ctx, "m"));
        let mass = quantity(ctx, "a", "mass")?;
        let half = ctx.rational(Rational::new(
            Integer::from_i64(1),
            Integer::from_i64(2),
            ctx.run(),
        )?)?;
        let root = ctx.power(ctx.power(mass, int(ctx, 2))?, half)?;
        let value = ctx.multiply(root, km)?;
        let result = ctx.multiply(ctx.multiply(int(ctx, 1000), mass)?, m)?;
        assert_eq!(verdict(ctx, value, m, result), EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn unit_conversion_evidence_does_not_erase_a_possible_pole() {
    with_ctx(|ctx| {
        let (km, m) = (unit(ctx, "km"), unit(ctx, "m"));
        let x = ctx.symbol("x", SymbolOptions::default())?;
        let reciprocal = ctx.power(x, int(ctx, -1))?;
        let value = ctx.multiply(reciprocal, km)?;
        let result = ctx.multiply(ctx.multiply(int(ctx, 1000), reciprocal)?, m)?;
        // This reader does not prove matching conditional domains when x may be zero.
        assert_eq!(verdict(ctx, value, m, result), EvidenceLevel::Unsupported);
        Ok(())
    });
}
