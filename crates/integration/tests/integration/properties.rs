//! Property: for random rational functions, the derivative of the result
//! is the integrand (the `integrate` checker raises `ClaimRefuted`
//! otherwise; the symbolic derivative uses engine dispatch).
use crate::engine::EvidenceLevel;
use crate::support::*;

struct Generator(u64);

impl Generator {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    fn small(&mut self) -> i64 {
        (self.next() % 7) as i64 - 3
    }

    fn polynomial(&mut self, degree: usize) -> String {
        let terms: Vec<String> = (0..=degree)
            .map(|power| format!("({})*x**{power}", self.small()))
            .collect();
        terms.join(" + ")
    }

    /// A product of linear and quadratic factors, some repeated.
    fn denominator(&mut self) -> String {
        let count = 1 + self.next() % 3;
        let mut factors = Vec::new();
        for _ in 0..count {
            let factor = if self.next().is_multiple_of(2) {
                format!("(x + ({}))", self.small())
            } else {
                format!("(x**2 + ({})*x + ({}))", self.small(), 1 + self.next() % 4)
            };
            let power = 1 + self.next() % 2;
            factors.push(format!("{factor}**{power}"));
        }
        factors.join("*")
    }

    fn rational(&mut self) -> String {
        let degree = (self.next() % 4) as usize;
        format!("({})/({})", self.polynomial(degree), self.denominator())
    }
}

fn check(seed: u64, count: usize, real: bool) {
    let mut generator = Generator(seed);
    let symbols: &[(&str, &str)] = if real { &[("x", "Reals")] } else { &[] };
    for _ in 0..count {
        let input = generator.rational();
        let level = evidence(symbols, &input);
        assert!(
            matches!(
                level,
                EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
            ),
            "{input}: {level:?}"
        );
    }
}

#[test]
#[ignore = "slow: seeded property sweep"]
fn random_rational_functions_differentiate_back() {
    check(0x5eed, 30, false);
    check(0xbeef, 30, true);
}

/// Known elementary by construction, with moving repeated poles, the
/// special exponential prime, and a logarithmic derivative. A held
/// integral would differentiate back too, so require completeness.
#[test]
#[ignore = "slow: generated differential tower reductions"]
fn elementary_tower_derivatives_are_recovered() {
    use crate::engine::*;
    let mut g = Generator(8127);
    for t in ["exp(x^2+x)", "log(x^2+1)"] {
        for _ in 0..5 {
            let q = format!("({t}+x+({}))", g.small());
            let p = g.polynomial(2);
            let input = format!("({p})/{q}^2+({})*log({q})+({p})*{t}^2", g.small());
            with_plain_ctx(|ctx| {
                let x = parse(ctx, "x");
                let primitive = parse(ctx, &input);
                let derivative =
                    ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
                let v = integrate_with(ctx, derivative, "x", "risch")?;
                assert!(
                    ctx.is_complete(v, IsCompleteOptions::default())?,
                    "{input}: {}",
                    text(ctx, v)
                );
                let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                let level = check(
                    ctx,
                    &[Value::Expr(derivative), Value::Expr(x)],
                    &Value::Expr(v),
                )?;
                assert!(
                    matches!(
                        level,
                        EvidenceLevel::NumericallyChecked | EvidenceLevel::VerinProved
                    ),
                    "{input}: {}",
                    text(ctx, v)
                );
                Ok(())
            });
        }
    }
}

#[test]
#[ignore = "slow: generated two-generator differential towers"]
fn elementary_nested_tower_derivatives_are_recovered() {
    use crate::engine::*;
    let mut g = Generator(1151);
    for t in [
        "exp(exp(x))",
        "exp(log(x)^2)",
        "log(1+exp(x))",
        "log(x*exp(x))",
        "log((x+1)*exp(x^2))",
        "log((1+x^2)*exp(1/x))",
        "log((1+exp(x))*exp(1/(1+exp(x))))",
        "(log(x*exp(x))+log((1+x)*exp(x)))",
    ] {
        for _ in 0..4 {
            let q = format!("({t}+x+({}))", g.small());
            let p = g.polynomial(2);
            let input = format!("({p})/{q}^2+({})*log({q})+({p})*{t}^2", g.small());
            with_plain_ctx(|ctx| {
                let x = parse(ctx, "x");
                let primitive = parse(ctx, &input);
                let derivative =
                    ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
                let actual = integrate_with(ctx, derivative, "x", "risch")?;
                assert!(
                    ctx.is_complete(actual, Default::default())?,
                    "{input}: {}",
                    text(ctx, actual)
                );
                let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                let level = check(
                    ctx,
                    &[Value::Expr(derivative), Value::Expr(x)],
                    &Value::Expr(actual),
                )?;
                assert!(
                    matches!(
                        level,
                        EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
                    ),
                    "{input}: {level:?}"
                );
                Ok(())
            });
        }
    }
}

#[test]
#[ignore = "slow: recursive coefficients in exponential and logarithmic towers"]
fn deeper_tower_modes_differentiate_back() {
    use crate::engine::*;
    for t in [
        "exp(exp(exp(x)))",
        "log(1+log(1+exp(x)))",
        "exp(exp(x)+1/(1+exp(x)))",
        "exp(1/(1+exp(x)))",
        "exp(1/(1+exp(exp(x))))",
        "exp(x+1/(1+exp(exp(x))))",
        "exp(exp(x)-x+1/(1+exp(exp(x))))",
        "exp(x+exp(x)/(1+exp(x^2)))",
        "exp(x+1/(1+exp(x)))",
        "exp(x+1/(1+log(x)))",
        "exp(x+log(x)/2+1/(1+log(x)))",
        "exp(1/(1+log(x)))",
        "exp(1/(1+log(1+exp(x))))",
        "exp(x^2+1/(1+log(1+exp(x))))",
        "exp(x+log(1+exp(x))/2+1/(1+log(1+exp(x))))",
        "exp(-2*x+log((1+exp(x))*(2+exp(x)))/2+1/(1+log((1+exp(x))*(2+exp(x)))))",
        "exp(x+log((1+exp(x))^2*(2+exp(x)))/2+1/(1+log((1+exp(x))^2*(2+exp(x)))))",
        "exp(x+log(1+exp(exp(x)))/2+1/(1+log(1+exp(exp(x)))))",
        "exp(x+log(1+(1+exp(x))*exp(exp(x)))/2+1/(1+log(1+(1+exp(x))*exp(exp(x)))))",
        "exp(x+log(1+exp(exp(exp(x))))/2+1/(1+log(1+exp(exp(exp(x))))))",
        "exp(x^2+log(1+exp(x))+1/(1+log(1+exp(x))))",
    ] {
        for j in [1, 2] {
            with_plain_ctx(|ctx| {
                let x = parse(ctx, "x");
                let source = if t == "exp(x+1/(1+exp(x)))" {
                    format!("(x^{j}+1/exp(x))*{t}")
                } else if t == "exp(exp(x)-x+1/(1+exp(exp(x))))" {
                    format!("(x^{j}+exp(x)/exp(exp(x)))*{t}")
                } else {
                    format!("x^{j}*{t}")
                };
                let primitive = parse(ctx, &source);
                let differentiate =
                    |v| ctx.force(ctx.derivative(v, x, DerivativeOptions::default())?);
                let derivative = differentiate(primitive)?;
                let actual = integrate_with(ctx, derivative, "x", "risch")?;
                assert!(
                    ctx.is_complete(actual, Default::default())?,
                    "{source}: {}",
                    text(ctx, actual)
                );
                if differentiate(actual)? != derivative {
                    let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                    let level = check(
                        ctx,
                        &[Value::Expr(derivative), Value::Expr(x)],
                        &Value::Expr(actual),
                    )?;
                    assert!(
                        matches!(
                            level,
                            EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
                        ),
                        "{source}: {level:?}"
                    );
                }
                Ok(())
            });
        }
    }
}

#[test]
#[ignore = "slow: polynomial and normal reductions for independently adjoined generators"]
fn independent_generators_differentiate_back() {
    use crate::engine::*;
    for source in [
        "x*log(x)*log(1+x)",
        "x*exp(x)*log(1+x)",
        "x*log(x)*log(1+x)*log(2+x)",
        "x*log(1+exp(x)+exp(x^2))",
        "x*log(1+exp(x))*exp(exp(x))",
        "log(1+x)*(log(1+exp(x))+1/(1+exp(x))^2)",
        "log(1+exp(x))*log(1+x)*log(2+x)",
        "log(1+exp(x))*(log(x+1)^2+log(x+2)*log(x+3))",
        "exp(x^3)*(1+exp(x))/(2+exp(x^2))",
        "x/(1+exp(x)+exp(x^2))",
        "x/(1+exp(x)+exp(x^2)+exp(x+x^2))",
        "x/(1+exp(x^2)+exp(x^2/2))",
    ] {
        with_plain_ctx(|ctx| {
            let x = parse(ctx, "x");
            let differentiate =
                |v| ctx.force(ctx.derivative(v, x, DerivativeOptions::default())?);
            let integrand = differentiate(parse(ctx, source))?;
            let actual = integrate_with(ctx, integrand, "x", "risch")?;
            assert!(
                ctx.is_complete(actual, Default::default())?,
                "{source}: {}",
                text(ctx, actual)
            );
            if differentiate(actual)? != integrand {
                let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
                let level = check(
                    ctx,
                    &[Value::Expr(integrand), Value::Expr(x)],
                    &Value::Expr(actual),
                )?;
                assert!(
                    matches!(
                        level,
                        EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
                    ),
                    "{source}: {level:?}"
                );
            }
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: derivative checks for composed exponential towers"]
fn dependent_composed_exponentials_differentiate_back() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (m, n) in [(1, 2), (2, 3), (3, 2), (1, -2)] {
            let den = format!("1+exp({m}*exp(x))+exp({n}*exp(x))");
            let diff = format!("{m}*exp(exp(x))^({m})+{n}*exp(exp(x))^({n})");
            let source = parse(ctx, &format!("1/({den})-x*exp(x)*({diff})/({den})^2"));
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let expected = parse(ctx, &format!("x/({den})"));
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(source), Value::Expr(x)],
                    &Value::Expr(result)
                )? <= EvidenceLevel::NumericallyChecked
            );
            assert!(
                check(
                    ctx,
                    &[Value::Expr(source), Value::Expr(x)],
                    &Value::Expr(expected)
                )? <= EvidenceLevel::NumericallyChecked
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: derivative checks over exponentials with logarithmic factors"]
fn exponential_coordinates_recover_positive_logarithmic_factors() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for n in [1, -1, 2, -2] {
            let t = "exp(exp(x))";
            let u = format!("exp(exp(x)+({n})*log(1+exp(x)))");
            let d = format!("1+{t}+{u}");
            let f = parse(
                ctx,
                &format!("1/({d})-x*exp(x)*({t}+(1+({n})/(1+exp(x)))*{u})/({d})^2"),
            );
            let actual = integrate_with(ctx, f, "x", "risch")?;
            assert!(
                ctx.is_complete(actual, Default::default())?,
                "{}",
                text(ctx, actual)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(actual))?
                    <= EvidenceLevel::NumericallyChecked
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: evaluate differentiated algebraic logarithms"]
fn signed_algebraic_residue_pairs_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for c in 1..=3 {
            let source = parse(
                ctx,
                &format!(
                    "(exp(x)+{c})/(exp(x)^3+{m}*x*exp(x)^2+({n}*x^2+1)*exp(x)+{p}*x^3+{c}*x+1)",
                    m = 3 * c,
                    n = 3 * c * c,
                    p = c * c * c
                ),
            );
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, source)
            );
            let derivative =
                ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            let at_zero =
                ctx.substitute(derivative, &[(x, parse(ctx, "0"))], Default::default())?;
            let expected =
                Rational::new(Integer::from_i64(c + 1), Integer::from_i64(3), ctx.run())?;
            let observed = evaluate_closed(ctx, at_zero, 35)?;
            assert!(
                match observed {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q == expected,
                    ClosedEvaluation::Real(RealComponent::Enclosed(ball)) => {
                        let (lo, hi) = ball.enclosure();
                        lo <= expected && expected <= hi
                    }
                    _ => false,
                },
                "{}",
                text(ctx, at_zero)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: derivative checks for composed logarithmic towers"]
fn dependent_composed_logarithms_differentiate_back() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for u in ["(1+exp(x))^2", "1+2*exp(x)+exp(x)^2", "(1+exp(x))^3"] {
            let source = parse(ctx, &format!("log({u})*log(1+exp(x))*exp(x)/(1+exp(x))"));
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(source), Value::Expr(x)],
                    &Value::Expr(result)
                )? <= EvidenceLevel::NumericallyChecked
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated mixed tower derivatives at multiple points"]
fn mixed_logarithmic_coordinates_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (m, n) in [(1, 1), (2, 1), (1, 2)] {
            let source = parse(
                ctx,
                &format!(
                    "(log((1+x^2)^{n}*(1+exp(x))^{m})-{n}*log(1+x^2)+log(1+exp(x)))*exp(x)/(1+exp(x))"
                ),
            );
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            for point in ["0", "1"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated Risch gauges checked by certified differentiation at two points"]
fn rational_gauge_at_primitive_infinity_differentiates_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (offset, u, du) in [(2, "x", "1"), (3, "x", "1"), (4, "log(x+1)", "1/(x+1)")] {
            let a = "log(x+1)";
            let t = format!("log({offset}+{u})");
            let source = parse(
                ctx,
                &format!(
                    "exp(({a}*{t}+1)/{t})*({a}*(1/(x+1)-({du})/(({offset}+{u})*{t}^2))+1/(x+1))"
                ),
            );
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            for point in ["1/2", "3"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated towers with mixed exponential argument relations"]
fn mixed_exponential_coordinates_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for n in [1, 2, 3] {
            let t = "exp(x^2)";
            let u = format!("exp({n}*x+{t})");
            let v = format!("exp({t})");
            let w = format!("exp({n}*x)");
            let d = format!("1+{u}+{w}*{v}");
            let source = parse(
                ctx,
                &format!("1/({d})-x*({n}+2*x*{t})*({u}+{w}*{v})/({d})^2"),
            );
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            for point in ["-1/2", "1"] {
                let at =
                    |value| ctx.substitute(value, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: joint fractional gauges checked by certified differentiation"]
fn cancelling_fractional_gauges_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for offset in [2, 3, 4] {
            let b = "log(x+1)";
            let t = format!("log((x+1)*(x+{offset})^2)");
            let dt = format!("1/(x+1)+2/(x+{offset})");
            let source = parse(
                ctx,
                &format!(
                    "exp(({b}*{t}+{t}^2+2)/(2*{t}))*(1/(x+1)+{b}*(1/(x+1)+1/(x+{offset})-({dt})/{t}^2))"
                ),
            );
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            for point in ["1/2", "3"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated primitive infinity modes checked by differentiation"]
fn fractional_shift_at_primitive_infinity_differentiates_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        let mut sources = vec![];
        for (n, m, j) in [
            (1, 0, 0),
            (2, 0, 0),
            (3, 0, 0),
            (1, 1, 0),
            (2, 2, 0),
            (1, 2, 1),
        ] {
            let s = "log(x+1)";
            let a = format!("(1+{s}^{})", 2 * n);
            let t = format!("log((x+1)^{j}*(x+2)^{m}*{a})");
            let ds = "1/(x+1)";
            let dt = format!("{j}*{ds}+{m}/(x+2)+{}*{s}^{}*{ds}/{a}", 2 * n, 2 * n - 1);
            let b = m / 2;
            sources.push(format!(
                "exp(1/{t}-{t}/2+{j}*{s}/2)*(x+2)^{b}*({n}*{s}^{}*{ds}/{a}+({b}-{m}/2)*{s}^{n}/(x+2)-{s}^{n}*({dt})/{t}^2)", n - 1,
            ));
        }
        let u = "log(x+1)";
        let s = format!("log(1+{u})");
        let a = format!("(1+{s}^2)");
        let t = format!("log(({u}+2)*{a})");
        let du = "1/(x+1)";
        let ds = format!("({du}/(1+{u}))");
        let dt = format!("({du}/({u}+2)+2*{s}*{ds}/{a})");
        sources.push(format!(
            "exp(1/{t}-{t}/2+{s}/3)*({ds}/{a}+{s}*({ds}/3-{du}/(2*({u}+2))-{dt}/{t}^2))"
        ));
        for source in sources {
            let source = parse(ctx, &source);
            let result = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
            for point in ["1", "3"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated dependencies between rational-argument positive logarithms"]
fn positive_logarithmic_dependencies_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (n, expanded) in [(2, "x^2+2*x+1"), (3, "x^3+3*x^2+3*x+1")] {
            for power in 1..=3 {
                let source = parse(ctx, &format!("log({expanded})*log(1+x)^{power}/(1+x)"));
                let result = integrate_with(ctx, source, "x", "risch")?;
                assert!(
                    ctx.is_complete(result, Default::default())?,
                    "{}",
                    text(ctx, source)
                );
                let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
                let known = parse(ctx, &format!("{n}*log(1+x)^{} / (1+x)", power + 1));
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, "2"))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(known)?)?)?;
                assert!(match evaluate_closed(ctx, diff, 40)? {
                    ClosedEvaluation::Real(RealComponent::Exact(z)) => z.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(ball)) => ball.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated Möbius radical pullbacks"]
fn rational_mobius_radical_primitives_are_recovered() {
    use crate::engine::*;
    let mut g = Generator(0x00c0_ffe5);
    for _ in 0..8 {
        let shift = 4 + g.small();
        let gap = 4 + g.small();
        let power = 4 + g.small();
        with_plain_ctx(|ctx| {
            declare(ctx, &[("x", "PositiveReals")]);
            let x = parse(ctx, "x");
            let model = parse(
                ctx,
                &format!("(1 + sqrt((x+{shift})/(x+{})))^(-{power})", shift + gap),
            );
            let input = ctx.force(ctx.derivative(model, x, DerivativeOptions::default())?)?;
            let primitive = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{}",
                text(ctx, input)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(primitive)
                )? <= EvidenceLevel::NumericallyChecked
            );
            Ok(())
        });
    }
    for slope in [1, 2, 4] {
        with_plain_ctx(|ctx| {
            declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
            let x = parse(ctx, "x");
            let source = format!("sqrt((a-{slope}*x)/(a+{slope}*x))/x");
            let f = parse(ctx, &source);
            let answer = integrate_with(ctx, f, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{source}: {}",
                text(ctx, answer)
            );
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert!(
                check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(answer))?
                    <= EvidenceLevel::NumericallyChecked
            );
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: differentiate every sampled conic branch"]
fn quadratic_radical_reduction_survives_specialization() {
    use crate::engine::*;
    let mut g = Generator(0x8eca_9153);
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("a", "Reals"),
                ("b", "Reals"),
                ("c", "Reals"),
            ],
        );
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|s| parse(ctx, s));
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for p in [-5, -1, 3] {
            let input = parse(ctx, &format!("(1+x+2*x^2)*(a*x^2+b*x+c)^({p}/2)"));
            let primitive = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(primitive, IsCompleteOptions::default())?,
                "{}",
                text(ctx, primitive)
            );
            let h = g.small();
            let w = 4 + g.small();
            for [aa, bb, cc] in [
                [w, -2 * w * h, w * h * h + 8],
                [-w, 2 * w * h, 40 - w * h * h],
                [w, -2 * w * h, w * h * h],
                [0, w, 8],
                [0, 0, w],
            ] {
                let replacements =
                    [(a, aa), (b, bb), (c, cc)].map(|(v, n)| (v, parse(ctx, &n.to_string())));
                let f = verin_rewriting::substitute(ctx, input, &replacements)?;
                let v = verin_rewriting::substitute(ctx, primitive, &replacements)?;
                assert!(ctx.is_complete(v, IsCompleteOptions::default())?);
                let evidence = check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(v))?;
                assert!(
                    evidence <= EvidenceLevel::NumericallyChecked,
                    "p={p}, Q={aa}x^2+{bb}x+{cc}: {evidence:?} for {}",
                    text(ctx, v)
                );
            }
        }
        Ok(())
    });
}

/// Recover a fractional primitive after dividing out a non-polynomial
/// coordinate's derivative. Require a complete answer before checking it.
#[test]
#[ignore = "slow: seeded pullback and independent checks"]
fn inverse_trig_pullback_differentiates_back() {
    use crate::engine::*;
    let mut g = Generator(0x873a_51d2);
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for p in [1, 3, 5, 7] {
            let scale = 4 + g.small();
            let f = parse(
                ctx,
                &format!("arctan({scale}*x)^({p}/2)/(1+{}*x^2)", scale * scale),
            );
            let answer = integrate_with(ctx, f, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{}",
                text(ctx, answer)
            );
            let level = check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(answer))?;
            assert!(level <= EvidenceLevel::NumericallyChecked, "{level:?}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: specialize both frequency branches and differentiate"]
fn affine_parts_preserve_the_zero_frequency_branch() {
    use crate::engine::*;
    let mut g = Generator(0x56ab_319d);
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("a", "Reals"),
                ("b", "Reals"),
                ("d", "Reals"),
            ],
        );
        let [x, d] = ["x", "d"].map(|s| parse(ctx, s));
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for mode in ["exp", "sin", "cos", "sinh", "cosh"] {
            let degree = 4 + g.small();
            let f = parse(ctx, &format!("(a+b*x)^{degree}*{mode}(1+d*x)"));
            let answer = integrate_with(ctx, f, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{mode}: {}",
                text(ctx, answer)
            );
            for rate in [0, 4 + g.small()] {
                let replacements = [(d, parse(ctx, &rate.to_string()))];
                let input = verin_rewriting::substitute(ctx, f, &replacements)?;
                let primitive = verin_rewriting::substitute(ctx, answer, &replacements)?;
                let level = check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(primitive),
                )?;
                assert!(
                    level <= EvidenceLevel::NumericallyChecked,
                    "{mode} at {rate}: {level:?}"
                );
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: check all degrees and discriminant signs after specialization"]
fn rational_quadratic_degree_and_discriminant_cases_differentiate() {
    use crate::engine::*;
    let mut g = Generator(0x957f_21a0);
    with_plain_ctx(|ctx| {
        declare(
            ctx,
            &[
                ("x", "Reals"),
                ("a", "Reals"),
                ("b", "Reals"),
                ("c", "Reals"),
            ],
        );
        let [x, a, b, c] = ["x", "a", "b", "c"].map(|s| parse(ctx, s));
        let input = parse(ctx, "(2*x^2+5*x+3)/(a*x^2+b*x+c)");
        let primitive = integrate_with(ctx, input, "x", "auto")?;
        assert!(
            ctx.is_complete(primitive, IsCompleteOptions::default())?,
            "{}",
            text(ctx, primitive)
        );
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for shift in [1, 2 + g.small()] {
            for [aa, bb, cc] in [
                [2, -4 * shift, 2 * shift * shift],
                [2, -4 * shift, 2 * shift * shift + 1],
                [2, -4 * shift, 2 * shift * shift - 1],
                [0, 2, 3],
                [0, 0, 3],
            ] {
                let parameters = [(a, aa), (b, bb), (c, cc)]
                    .map(|(symbol, n)| (symbol, parse(ctx, &n.to_string())));
                let f = verin_rewriting::substitute(ctx, input, &parameters)?;
                let v = verin_rewriting::substitute(ctx, primitive, &parameters)?;
                assert!(ctx.is_complete(v, IsCompleteOptions::default())?);
                let e = check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(v))?;
                assert!(
                    e <= EvidenceLevel::NumericallyChecked,
                    "{aa}, {bb}, {cc}: {e:?}"
                );
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: all three binomial reductions and both real chart signs"]
fn elementary_binomial_differentials_pull_back() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("t", "PositiveReals")]);
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for (variable, sources) in [
            (
                "x",
                [
                    "x^2*(2+3*x^4)^(1/4)",
                    "(2+3*x^4)^(3/4)",
                    "x^2*sqrt(2+3*x^6)",
                ],
            ),
            (
                "t",
                [
                    "t^(1/3)/(2+3*t^(2/3))",
                    "t^3*(2+3*t^4)^(-2/3)",
                    "t^2*(2+3*t^6)^(3/2)",
                ],
            ),
        ] {
            let x = parse(ctx, variable);
            for source in sources {
                let f = parse(ctx, source);
                let answer = integrate_with(ctx, f, variable, "auto")?;
                assert!(
                    ctx.is_complete(answer, IsCompleteOptions::default())?,
                    "{source}: {}",
                    text(ctx, answer)
                );
                let e = check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(answer))?;
                assert!(e <= EvidenceLevel::NumericallyChecked, "{source}: {e:?}");
            }
        }
        let f = parse(ctx, "t^2*(2+3*t^4)^(2/3)");
        assert!(!ctx.is_complete(
            integrate_with(ctx, f, "t", "auto")?,
            IsCompleteOptions::default()
        )?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: rationalize and differentiate conics without small rational points"]
fn euler_charts_do_not_require_a_rational_affine_point() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("c", "PositiveReals")]);
        let x = parse(ctx, "x");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for f in [
            "sqrt(x^2+2)/(x+1)^2",
            "sqrt(3*x^2+7)/(x+1)^2",
            "sqrt(3-x^2)/(1+x^2)",
            "1/(sqrt(x^2+c)*(2+x)^2)",
        ] {
            let input = parse(ctx, f);
            let answer = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{f}: {}",
                text(ctx, answer)
            );
            let e = check(
                ctx,
                &[Value::Expr(input), Value::Expr(x)],
                &Value::Expr(answer),
            )?;
            assert!(e <= EvidenceLevel::NumericallyChecked, "{f}: {e:?}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: check rotated rational charts and signed integer-power reductions"]
fn wave_charts_keep_regular_points_and_integrate_signed_powers() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "PositiveReals")]);
        let x = parse(ctx, "x");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for f in [
            "1/((1-sin(x))*(2+cos(x)))",
            "1/((1+sin(x))*(2+cos(x)))",
            "1/(cos(x)+sin(x)-1)",
            "sin(a*x)^6*cos(a*x)^(-3)",
            "sinh(a*x)^6*cosh(a*x)^(-3)",
        ] {
            let input = parse(ctx, f);
            let answer = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{f}: {}",
                text(ctx, answer)
            );
            let e = check(
                ctx,
                &[Value::Expr(input), Value::Expr(x)],
                &Value::Expr(answer),
            )?;
            assert!(e <= EvidenceLevel::NumericallyChecked, "{f}: {e:?}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: check fractional rates, a pole, and a symbolic offset"]
fn rational_exponential_modes_use_a_common_fractional_rate() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for f in [
            "1/(exp(x/2)+exp(x/3))",
            "exp(x/3)/(1-exp(x/2))",
            "1/(exp(x)+exp(a+x/2))",
        ] {
            let input = parse(ctx, f);
            let answer = integrate_with(ctx, input, "x", "auto")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{f}: {}",
                text(ctx, answer)
            );
            let e = check(
                ctx,
                &[Value::Expr(input), Value::Expr(x)],
                &Value::Expr(answer),
            )?;
            assert!(e <= EvidenceLevel::NumericallyChecked, "{f}: {e:?}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exercise checked OSR inverse-wave moves across signs and at poles"]
fn inverse_hyperbolic_compositions_can_use_elementary_osr_rules() {
    use crate::engine::*;
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
        for f in [
            "artanh(tanh(2+x))^4",
            "arsinh(sinh(2+x))^3",
            "1/artanh(tanh(2+x))",
            "arcosh(cosh(x))^4",
        ] {
            let input = parse(ctx, f);
            let answer = integrate_with(ctx, input, "x", "rubi")?;
            assert!(
                ctx.is_complete(answer, IsCompleteOptions::default())?,
                "{f}: {}",
                text(ctx, answer)
            );
            let e = check(
                ctx,
                &[Value::Expr(input), Value::Expr(x)],
                &Value::Expr(answer),
            )?;
            assert!(e <= EvidenceLevel::NumericallyChecked, "{f}: {e:?}");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: differential Hermite reduction of high-order tower poles"]
fn risch_reduces_high_multiplicities_before_limiting_residue_degree() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};

    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (t, dt) in [("exp(x^2)", "2*x*exp(x^2)"), ("log(x)", "1/x")] {
            let d = format!("2+{t}");
            for n in [12, 14] {
                // D[(x+1)/(2+t)^n], written over one denominator so
                // the exact derivative cannot be recognized by a pullback.
                let source = parse(ctx, &format!("(({d})-{n}*(x+1)*({dt}))/({d})^{}", n + 1));
                let result = integrate_with(ctx, source, "x", "risch")?;
                assert!(
                    ctx.is_complete(result, Default::default())?,
                    "{}",
                    text(ctx, result)
                );
                let back = ctx.force(ctx.derivative(result, x, DerivativeOptions::default())?)?;
                for point in ["1/2", "3/2"] {
                    let at =
                        |expr| ctx.substitute(expr, &[(x, parse(ctx, point))], Default::default());
                    let delta = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                    assert!(match evaluate_closed(ctx, delta, 38)? {
                        ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                        ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                        _ => false,
                    });
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: high-degree rational-exponent Risch equations and differentiation"]
fn rational_risch_equation_handles_sparse_high_degree_inputs() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for n in [129, 145] {
            let source = parse(
                ctx,
                &format!("x^{}*({n}*(1+x^2)^2-2*x^2)*exp(1/(1+x^2))/(1+x^2)^2", n - 1),
            );
            let primitive = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(primitive, Default::default())?,
                "{}",
                text(ctx, primitive)
            );
            let back = ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
            for point in ["-1", "1"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let delta = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, delta, 38)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: algebraic logarithmic residues and derivative checking"]
fn large_constant_residue_polynomials_recover_elementary_primitives() {
    use crate::engine::*;

    for n in [13, 14] {
        with_plain_ctx(|ctx| {
            let x = parse(ctx, "x");
            let f = parse(ctx, &format!("2*x*exp(x^2)/(1+exp(x^2)^{n})"));
            let primitive = integrate_with(ctx, f, "x", "risch")?;
            assert!(
                ctx.is_complete(primitive, Default::default())?,
                "{}",
                text(ctx, primitive)
            );
            let checker = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            let evidence = checker(
                ctx,
                &[Value::Expr(f), Value::Expr(x)],
                &Value::Expr(primitive),
            )?;
            assert!(
                matches!(
                    evidence,
                    EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
                ),
                "{evidence:?}"
            );
            Ok(())
        });
    }
}

#[test]
#[ignore = "slow: derivative checks for high-degree Risch mode descent"]
fn nested_risch_equations_keep_high_degree_supplied_by_the_input() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (t, dt) in [("exp(x)", "exp(x)"), ("log(x)", "1/x")] {
            for n in [129, 133] {
                let h = format!("2*x-({dt})/(1+{t})^2");
                let wave = format!("exp(x^2+1/(1+{t}))");
                let source = parse(
                    ctx,
                    &format!("{wave}*(({t}^{n}+1)*({h})+{n}*({dt})*{t}^{})", n - 1),
                );
                let answer = integrate_with(ctx, source, "x", "risch")?;
                assert!(
                    ctx.is_complete(answer, Default::default())?,
                    "{}",
                    text(ctx, answer)
                );
                let back = ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, "2"))], Default::default());
                let delta = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(source)?)?)?;
                assert!(match evaluate_closed(ctx, delta, 48)? {
                    ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                    ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                    _ => false,
                });
                let impossible = parse(
                    ctx,
                    &format!("{wave}*(1+({t}^{n}+1)*({h})+{n}*({dt})*{t}^{})", n - 1),
                );
                let held = integrate_with(ctx, impossible, "x", "risch")?;
                let parts = ctx.incomplete_parts(held, Default::default())?;
                let [part] = parts.as_slice() else {
                    panic!("{}", text(ctx, held));
                };
                let [attempt] = part.attempts.as_slice() else {
                    panic!("{parts:?}");
                };
                assert_eq!(attempt.outcome, "not elementary");
                assert!(attempt.reason.contains("Risch differential equation"));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: derivative replay at high exponential resonances"]
fn nested_risch_equations_keep_large_resonant_modes_close_to_the_input_degree() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (mode, power) in [(129, "exp(x)^130"), (-133, "1/exp(x)^132")] {
            let wave = format!("exp(-({mode})*x+1/(1+exp(x)))");
            let rhs = format!("-({power})/(1+exp(x))^2");
            let source = parse(ctx, &format!("{wave}*({rhs})"));
            let answer = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{}",
                text(ctx, answer)
            );
            let derivative =
                ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
            let at = |e| ctx.substitute(e, &[(x, parse(ctx, "0"))], Default::default());
            let delta = ctx.add(
                at(derivative)?,
                ctx.multiply(parse(ctx, "-1"), at(source)?)?,
            )?;
            assert!(match evaluate_closed(ctx, delta, 44)? {
                ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                _ => false,
            });
            let held = integrate_with(ctx, parse(ctx, &format!("{wave}*({rhs}+1)")), "x", "risch")?;
            let parts = ctx.incomplete_parts(held, Default::default())?;
            let [part] = parts.as_slice() else {
                panic!("{}", text(ctx, held))
            };
            let [attempt] = part.attempts.as_slice() else {
                panic!("{parts:?}")
            };
            assert_eq!(attempt.outcome, "not elementary");
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: nested limited integration and original derivative check"]
fn limited_integration_handles_high_order_normal_poles_in_lower_fields() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (t, dt) in [("exp(x)", "exp(x)"), ("log(x)", "1/x")] {
            for n in [13, 15] {
                let log = format!("log(2+{t})");
                let source = format!(
                    "({dt})/((2+{t})*(1+{t})^{n})-{n}*({dt})*{log}/(1+{t})^{}",
                    n + 1
                );
                let f = parse(ctx, &source);
                let primitive = integrate_with(ctx, f, "x", "risch")?;
                assert!(
                    ctx.is_complete(primitive, Default::default())?,
                    "{}",
                    text(ctx, primitive)
                );
                let back =
                    ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
                for point in ["2", "3"] {
                    let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                    let delta = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(f)?)?)?;
                    assert!(match evaluate_closed(ctx, delta, 44)? {
                        ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                        ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                        _ => false,
                    });
                }
                let held = integrate_with(
                    ctx,
                    parse(ctx, &format!("{source}+{log}/(1+{t})")),
                    "x",
                    "risch",
                )?;
                let parts = ctx.incomplete_parts(held, Default::default())?;
                let [part] = parts.as_slice() else {
                    panic!("{}", text(ctx, held));
                };
                let [attempt] = part.attempts.as_slice() else {
                    panic!("{parts:?}");
                };
                assert_eq!(attempt.outcome, "not elementary");
                assert!(attempt.reason.contains("limited logarithmic equation"));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: derivative replay for affine integration through a lower exponential"]
fn affine_logarithmic_modes_preserve_constraints_below_an_exponential() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        for (n, e, de, l, dl) in [
            (2, "exp(x)+2", "exp(x)", "log(x)", "1/x"),
            (3, "exp(x)+1/exp(x)+2", "exp(x)-1/exp(x)", "log(x)", "1/x"),
            (
                2,
                "exp(log(x+1)/2+1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2",
                "exp(log(x+1)/2+1/(1+log(x+1)))*(1+log(x+1))*((1/2-1/(1+log(x+1))^2)*(1/(x+1)))+(exp(log(x+1)/2+1/(1+log(x+1)))+1)*(1/(x+1))",
                "log((x+2)*exp(log(x+1)/2+1/(1+log(x+1))))",
                "1/(x+2)+((1/2-1/(1+log(x+1))^2)*(1/(x+1)))",
            ),
            (
                2,
                "exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))+log(1+exp(x))+2",
                "exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))*((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))+(exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))+1)*(exp(x)/(1+exp(x)))",
                "log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))",
                "1/(x+2)+((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))",
            ),
            (
                2,
                "exp(log(2+log(x+1))/2+1/(1+log(2+log(x+1))))*(1+log(2+log(x+1)))+log(2+log(x+1))+2",
                "exp(log(2+log(x+1))/2+1/(1+log(2+log(x+1))))*(1+log(2+log(x+1)))*((1/2-1/(1+log(2+log(x+1)))^2)*(1/((2+log(x+1))*(x+1))))+(exp(log(2+log(x+1))/2+1/(1+log(2+log(x+1))))+1)*(1/((2+log(x+1))*(x+1)))",
                "log((x+2)*exp(log(2+log(x+1))/2+1/(1+log(2+log(x+1)))))",
                "1/(x+2)+((1/2-1/(1+log(2+log(x+1)))^2)*(1/((2+log(x+1))*(x+1))))",
            ),
            (
                2,
                "exp(x^2+1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2",
                "exp(x^2+1/(1+log(x+1)))*(2*x*(1+log(x+1))+(1-1/(1+log(x+1)))/(x+1))+1/(x+1)",
                "log((x+2)*exp(x^2+1/(1+log(x+1))))",
                "(1/(x+2)+2*x-1/((x+1)*(1+log(x+1))^2))",
            ),
            (
                2,
                "exp(log(x+1)+1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2",
                "(exp(log(x+1)+1/(1+log(x+1)))*(2+log(x+1)-1/(1+log(x+1)))+1)/(x+1)",
                "log((x+2)*exp(log(x+1)+1/(1+log(x+1))))",
                "(1/(x+2)+(1-1/(1+log(x+1))^2)/(x+1))",
            ),
            (
                2,
                "exp(1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2",
                "(exp(1/(1+log(x+1)))*(1-1/(1+log(x+1)))+1)/(x+1)",
                "log((x+2)*exp(1/(1+log(x+1))))",
                "(1/(x+2)-1/((x+1)*(1+log(x+1))^2))",
            ),
            (
                3,
                "1/(exp(1/(1+log(x+1)))*(1+log(x+1)))+log(x+1)+2",
                "(1-log(x+1)/(exp(1/(1+log(x+1)))*(1+log(x+1))^3))/(x+1)",
                "log((x+2)*exp(1/(1+log(x+1))))",
                "(1/(x+2)-1/((x+1)*(1+log(x+1))^2))",
            ),
            (
                2,
                "exp(1/(1+exp(x)))*exp(x)+exp(x)+2",
                "(1-exp(x)/(1+exp(x))^2)*exp(1/(1+exp(x)))*exp(x)+exp(x)",
                "log(x*exp(1/(1+exp(x))))",
                "(1/x-exp(x)/(1+exp(x))^2)",
            ),
            (
                3,
                "1/(exp(1/(1+exp(x)))*(1+exp(x)))+2",
                "-exp(x)^2/(exp(1/(1+exp(x)))*(1+exp(x))^3)",
                "log(x*exp(1/(1+exp(x))))",
                "(1/x-exp(x)/(1+exp(x))^2)",
            ),
            (
                2,
                "exp(exp(x))*exp(x)+exp(x)+2",
                "(1+exp(x))*exp(exp(x))*exp(x)+exp(x)",
                "log(x*exp(exp(x)))",
                "(1/x+exp(x))",
            ),
            (
                3,
                "1/(exp(exp(x))*(1+exp(x)))+2",
                "-exp(x)*(2+exp(x))/(exp(exp(x))*(1+exp(x))^2)",
                "log(x*exp(exp(x)))",
                "(1/x+exp(x))",
            ),
            (
                2,
                "exp(x)*exp(x^2)+exp(x)+2",
                "(1+2*x)*exp(x)*exp(x^2)+exp(x)",
                "log(x)",
                "1/x",
            ),
            (
                3,
                "exp(x^2)*exp(x)/(1+exp(x))+exp(x)+2",
                "exp(x^2)*exp(x)*(2*x+1/(1+exp(x)))/(1+exp(x))+exp(x)",
                "log(x)",
                "1/x",
            ),
        ] {
            let wave = format!("exp(1/(1+{l}))");
            let rhs = format!(
                "({de})*({l})^{n}+({e})*({l})^{}*({n}-({l})/(1+{l})^2)*({dl})",
                n - 1
            );
            let source = parse(ctx, &format!("{wave}*({rhs})"));
            let answer = integrate_with(ctx, source, "x", "risch")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{}",
                text(ctx, answer)
            );
            let derivative =
                ctx.force(ctx.derivative(answer, x, DerivativeOptions::default())?)?;
            let at = |e| ctx.substitute(e, &[(x, parse(ctx, "2"))], Default::default());
            let delta = ctx.add(
                at(derivative)?,
                ctx.multiply(parse(ctx, "-1"), at(source)?)?,
            )?;
            assert!(match evaluate_closed(ctx, delta, 46)? {
                ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b.contains_zero(),
                _ => false,
            });
            let held = integrate_with(ctx, parse(ctx, &format!("{wave}*({rhs}+1)")), "x", "risch")?;
            let parts = ctx.incomplete_parts(held, Default::default())?;
            let [part] = parts.as_slice() else {
                panic!("{}", text(ctx, held));
            };
            let [attempt] = part.attempts.as_slice() else {
                panic!("{parts:?}");
            };
            assert_eq!(attempt.outcome, "not elementary");
            assert!(attempt.reason.contains("Risch differential equation"));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified differentiation of generated positive power towers"]
fn positive_variable_power_towers_differentiate_back() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "PositiveReals")]);
        let x = parse(ctx, "x");
        let mut sources = vec!["(1+log(x))*exp(x^x)*x^(2*x)".to_owned()];
        for base in [2, 3, 5] {
            for degree in [2, 3, 4] {
                sources.push(format!("x^{}*{base}^(x^{degree})", degree - 1));
            }
            sources.push(format!("{base}^log(x+1)/(x+1)"));
            sources.push(format!("(1+2*log({base})*x^2)*{base}^(x^2)"));
            sources.push(format!(
                "(2*x*log({base})*(1+x^2)-2*x)*{base}^(x^2)/(1+x^2)^2"
            ));
        }
        for source in sources {
            let f = parse(ctx, &source);
            let primitive = integrate_with(ctx, f, "x", "risch")?;
            assert!(ctx.is_complete(primitive, Default::default())?, "{source}");
            let back = ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
            for point in ["1/2", "3/2"] {
                let at = |e| ctx.substitute(e, &[(x, parse(ctx, point))], Default::default());
                let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(f)?)?)?;
                assert!(
                    match evaluate_closed(ctx, diff, 44)? {
                        ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                        ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =>
                            ball.contains_zero(),
                        _ => false,
                    },
                    "{source} at {point}: {}",
                    text(ctx, diff)
                );
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified differentiation on both real logarithmic cells"]
fn real_logarithmic_modes_keep_the_absolute_branch() {
    use crate::engine::*;
    use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed};
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        let a = parse(ctx, "a");
        for (source, parameters) in [
            ("log(abs(x^2-a^2))", &["0", "1", "2"][..]),
            ("x^2*log(abs((x-a)/(x+a)))", &["0", "1", "2"][..]),
            ("x*log(abs(x^2-1))^3", &["1"][..]),
        ] {
            let f = parse(ctx, source);
            let primitive = integrate_with(ctx, f, "x", "risch")?;
            assert!(ctx.is_complete(primitive, Default::default())?, "{source}");
            let back = ctx.force(ctx.derivative(primitive, x, DerivativeOptions::default())?)?;
            for parameter in parameters {
                for point in ["-3", "1/2", "3"] {
                    let positions = &[(x, parse(ctx, point)), (a, parse(ctx, parameter))];
                    let at = |e| ctx.substitute(e, positions, Default::default());
                    let diff = ctx.add(at(back)?, ctx.multiply(parse(ctx, "-1"), at(f)?)?)?;
                    assert!(
                        match evaluate_closed(ctx, diff, 44)? {
                            ClosedEvaluation::Real(RealComponent::Exact(q)) => q.is_zero(),
                            ClosedEvaluation::Real(RealComponent::Enclosed(ball)) =>
                                ball.contains_zero(),
                            _ => false,
                        },
                        "{source} at x={point}, a={parameter}: {}",
                        text(ctx, diff)
                    );
                }
            }
        }
        Ok(())
    });
}

/// Several levels at each of two coprime factors must survive recombination.
/// Both terms have rational primitives, independently of residue handling.
#[test]
#[ignore = "slow: exact differentiation at several pole multiplicities"]
fn mixed_high_multiplicity_poles_differentiate_back() {
    use crate::engine::*;
    let mut random = Generator(0x82611);
    with_plain_ctx(|ctx| {
        let x = parse(ctx, "x");
        for (m, n) in [(3, 4), (4, 6), (6, 7)] {
            let p = random.polynomial(2);
            let q = random.polynomial(2);
            let known = parse(ctx, &format!("({p})/(x^2+1)^{m} + ({q})/(x-2)^{n}"));
            let input = ctx.force(ctx.derivative(known, x, Default::default())?)?;
            let actual = integrate_with(ctx, input, "x", "hermite")?;
            assert!(ctx.is_complete(actual, Default::default())?, "{m}, {n}");
            let check = ctx.registry().checkers(ctx.operation("integrate").unwrap())[0];
            assert_eq!(
                check(
                    ctx,
                    &[Value::Expr(input), Value::Expr(x)],
                    &Value::Expr(actual)
                )?,
                EvidenceLevel::VerinProved,
                "{m}, {n}",
            );
        }
        Ok(())
    });
}
