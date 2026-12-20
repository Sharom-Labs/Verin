use crate::support::*;

#[test]
fn hermite_reduction_finds_the_rational_part() {
    assert_eq!(integral("1/(x - 1)**2"), "-1/(x - 1)");
    assert_eq!(integral("(3*x**2 + 1)/(x**3 + x)**2"), "-1/(x³ + x)");
}

#[test]
fn rational_residues_give_logarithms() {
    assert_eq!(integral("1/x"), "log(x)  (¬(x ∈ NonpositiveReals))");
    assert_eq!(
        integral("1/(x**2 - 1)"),
        "-log(x + 1)/2 + log(x - 1)/2  (¬(x - 1 ∈ NonpositiveReals), ¬(x + 1 ∈ NonpositiveReals), x² - 1 ≠ 0)"
    );
    assert_eq!(
        integral("(x + 1)/(x**2 + 2*x + 5)"),
        "log(x² + 2·x + 5)/2  (¬(x² + 2·x + 5 ∈ NonpositiveReals))"
    );
}

#[test]
fn quadratic_residues_give_radicals() {
    assert_eq!(
        integral("1/(x**2 - 2)"),
        "-log(x + √2)·√2/4 + log(x - √2)·√2/4  (¬(x - √2 ∈ NonpositiveReals), ¬(x + √2 ∈ NonpositiveReals), x² - 2 ≠ 0)"
    );
    assert_eq!(
        integral("1/(x**2 + 1)"),
        "-log(x - ⅈ)·ⅈ/2 + log(x + ⅈ)·ⅈ/2  (¬(x - ⅈ ∈ NonpositiveReals), ¬(x + ⅈ ∈ NonpositiveReals), x² + 1 ≠ 0)"
    );
}

#[test]
fn higher_residues_give_root_values() {
    let result = integral("1/(x**3 + x + 1)");
    assert!(result.starts_with(
        "log(x - 62·root((t ↦ -3·t + 31·t³ - 1), 0)²/9 + 31·root((t ↦ -3·t + 31·t³ - 1), 0)/9 + 4/9)·root((t ↦ -3·t + 31·t³ - 1), 0)"
    ));
    assert_eq!(result.matches("root((").count(), 15);
}

#[test]
fn mixed_rational_and_logarithmic_parts() {
    assert_eq!(
        integral("1/(x**2*(x + 1))"),
        "log(x + 1) - log(x) - 1/x  (¬(x ∈ NonpositiveReals), ¬(x + 1 ∈ NonpositiveReals))"
    );
}

#[test]
#[ignore = "slow: exact differentiation of grouped residues at eight poles"]
fn grouped_rational_residues_recover_the_integrand() {
    // Nonmonic denominator with eight simple rational poles. They share
    // just three distinct residues, so this exercises grouped logarithms.
    let input = "(30*x**7 + 12*x**6 - 1520*x**5 - 2034*x**4 + 12928*x**3 + 17760*x**2 - 40472*x + 43536) \
        / (6*x**8 + 19*x**7 - 389*x**6 - 881*x**5 + 6859*x**4 + 8686*x**3 - 31316*x**2 - 7464*x + 10080)";
    use crate::engine::*;
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let input = parse(ctx, input);
        let answer = integrate_with(ctx, input, "x", "hermite")?;
        assert!(ctx.is_complete(answer, IsCompleteOptions::default())?);
        // Compare formal derivatives on the answer's domain.
        let value = |e| match ctx.view(e) {
            Ok(NodeView::Guarded { value, .. }) => value,
            _ => e,
        };
        let derivative =
            ctx.force(ctx.derivative(value(answer), x, DerivativeOptions::default())?)?;
        let difference = ctx.add(value(derivative), ctx.multiply(parse(ctx, "-1"), input)?)?;
        let reduced = ctx.force(ctx.cancel(difference, CancelOptions::default())?)?;
        assert_eq!(value(reduced), parse(ctx, "0"));
        Ok(())
    });
}

#[test]
fn hermite_preserves_both_parameter_and_coordinate_poles() {
    use crate::engine::*;
    with_ctx(|ctx| {
        let real = ctx.registry().function("Reals").unwrap();
        let domain = ctx.construct(real, &[])?;
        let a = ctx.symbol(
            "a",
            SymbolOptions {
                domain: Some(domain),
                ..Default::default()
            },
        )?;
        let x = ctx.symbol(
            "x",
            SymbolOptions {
                domain: Some(domain),
                ..Default::default()
            },
        )?;
        let one = parse(ctx, "1");
        let two = parse(ctx, "2");
        let zero = parse(ctx, "0");
        let minus_one = parse(ctx, "-1");
        let ax = ctx.multiply(a, x)?;
        let denominator = ctx.add(ax, a)?;
        let input = ctx.multiply(
            ctx.add(ctx.multiply(ax, x)?, ax)?,
            ctx.power(denominator, minus_one)?,
        )?;
        let output = ctx.force(ctx.integrate(
            input,
            x,
            IntegrateOptions {
                method: IntegrateMethod::Hermite,
                ..Default::default()
            },
        )?)?;
        let at = |f, ap, xp| ctx.substitute(f, &[(a, ap), (x, xp)], Default::default());
        for (ap, xp) in [(zero, two), (one, minus_one)] {
            assert!(matches!(
                at(input, ap, xp).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
            assert!(matches!(
                at(output, ap, xp).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        assert_eq!(at(output, one, two)?, two);
        // The same contract applies without parameters.
        let input = ctx.multiply(
            ctx.add(ctx.power(x, two)?, minus_one)?,
            ctx.power(ctx.add(x, minus_one)?, minus_one)?,
        )?;
        let primitive = ctx.force(ctx.integrate(
            input,
            x,
            IntegrateOptions {
                method: IntegrateMethod::Hermite,
                ..Default::default()
            },
        )?)?;
        assert!(matches!(
            at(primitive, one, one).unwrap_err().kind,
            ErrorKind::Undefined { .. }
        ));
        assert_eq!(at(primitive, one, two)?, parse(ctx, "4"));
        Ok(())
    });
}
