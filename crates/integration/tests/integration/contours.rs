use crate::{engine::*, support::*};
use verin_arithmetic::Ball;
use verin_checking::checkers::{ClosedEvaluation, RealComponent, evaluate_closed, integrate_real};

fn definite(ctx: &Ctx<'_>, input: Expr, bounds: &str) -> Result<Expr, Error> {
    let x = parse(ctx, "x");
    ctx.force(ctx.integrate(
        input,
        x,
        IntegrateOptions {
            over: Some(Value::Expr(parse(ctx, bounds))),
            ..Default::default()
        },
    )?)
}

fn enclosed(ctx: &Ctx<'_>, expr: Expr) -> Result<Ball, Error> {
    Ok(match evaluate_closed(ctx, expr, 48)? {
        ClosedEvaluation::Real(RealComponent::Enclosed(b)) => b,
        ClosedEvaluation::Real(RealComponent::Exact(r)) => Ball::from_rational(&r, 48, ctx.run())?,
        _ => panic!("not an enclosed real number: {}", text(ctx, expr)),
    })
}

#[test]
#[ignore = "slow: certified quadrature and isolation of complex poles"]
fn residues_agree_with_independent_real_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for (source, bounds, endpoints, tail_denominator) in [
            ("1/(1+x^4)", "(-∞,∞)", (-16, 16), 6144),
            ("1/(1+x^4)^2", "(0,∞)", (0, 8), 14_680_064),
            ("1/(1+(x-2)^4)^2", "(-∞,2)", (-6, 2), 14_680_064),
            ("cos(2*x+1)/(1+x^4)", "(-∞,∞)", (-16, 16), 6144),
            ("sin(x)*x/(1+x^4)^2", "(0,∞)", (0, 8), 1_572_864),
        ] {
            let input = parse(ctx, source);
            let result = definite(ctx, input, bounds)?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{source}: {}",
                text(ctx, result)
            );
            let value = enclosed(ctx, result)?;
            let lambda = verin_rewriting::binder::abstract_body(ctx, input, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                panic!("expected lambda");
            };
            let r = |n| Rational::from_integer(Integer::from_i64(n));
            let quadrature = integrate_real(ctx, body, &r(endpoints.0), &r(endpoints.1), 30)?
                .expect("certified bounded integral");
            // On the omitted rays, |sin| and |cos| are at most 1 and
            // 1/(1+x^4)^m is at most |x|^(-4m). Integrate the bound,
            // including the possible x numerator, exactly.
            let tail = r(tail_denominator).reciprocal()?;
            let diff = quadrature.subtract(&value, 42)?;
            assert!(
                diff.enclosure().0 <= tail && diff.enclosure().1 >= tail.negate(),
                "{source}: {}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified real panels for a moving weighted ray"]
fn weighted_rays_at_symbolic_endpoints_match_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        let a = parse(ctx, "a");
        let f = parse(ctx, "cos(2*x-2*a)/(1+(2*x-2*a)^2)^2");
        let right = definite(ctx, f, "(a,∞)")?;
        let left = definite(ctx, f, "(-∞,a)")?;
        let reverse = definite(ctx, f, "(∞,a)")?;
        for result in [right, left, reverse] {
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
        }
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        // After translation the absolute density is at most 1/(16 t^4)
        // beyond |t|=4, so each omitted tail contributes at most 1/3072.
        let tail = rat(3072).reciprocal()?;
        for origin in [-2, 3] {
            let shifts = &[(a, parse(ctx, &origin.to_string()))];
            let at = |e| ctx.substitute(e, shifts, Default::default());
            let lambda = verin_rewriting::binder::abstract_body(ctx, at(f)?, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let r = enclosed(ctx, at(right)?)?;
            assert!(r.add(&enclosed(ctx, at(reverse)?)?, 44)?.contains_zero());
            for (answer, start, end) in [(right, origin, origin + 4), (left, origin - 4, origin)] {
                let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
                for panel in start..end {
                    let piece = integrate_real(ctx, body, &rat(panel), &rat(panel + 1), 30)?
                        .expect("certified finite panel");
                    area = area.add(&piece, 44)?;
                }
                let diff = area.subtract(&enclosed(ctx, at(answer)?)?, 44)?;
                assert!(diff.enclosure().0 <= tail && diff.enclosure().1 >= tail.negate());
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: root isolation and certified panels for varying ray origins"]
fn rational_keyholes_with_varying_endpoints_match_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        let a = parse(ctx, "a");
        let input = parse(ctx, "1/(1+x^4)^2");
        let right = definite(ctx, input, "(a,∞)")?;
        let left = definite(ctx, input, "(-∞,a)")?;
        let reversed = definite(ctx, input, "(∞,a)")?;
        for answer in [left, right, reversed] {
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{}",
                text(ctx, answer)
            );
        }
        let lambda = verin_rewriting::binder::abstract_body(ctx, input, &[x])?;
        let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
            unreachable!()
        };
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let tail = rat(7 * 8_i64.pow(7)).reciprocal()?;
        for n in [-2_i64, 0, 3] {
            let at = |e| ctx.substitute(e, &[(a, parse(ctx, &n.to_string()))], Default::default());
            let r = enclosed(ctx, at(right)?)?;
            let l = enclosed(ctx, at(left)?)?;
            assert!(r.add(&enclosed(ctx, at(reversed)?)?, 44)?.contains_zero());
            for (value, start, end) in [(r, n, 8), (l, -8, n)] {
                let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
                for j in start..end {
                    let panel = integrate_real(ctx, body, &rat(j), &rat(j + 1), 31)?
                        .expect("certified panel");
                    area = area.add(&panel, 44)?;
                }
                let (lo, hi) = value.subtract(&area, 44)?.enclosure();
                assert!(lo <= tail && hi >= rat(0), "a={n}");
            }
        }
        let direct = enclosed(ctx, definite(ctx, input, "(sqrt(2),∞)")?)?;
        let lo = Rational::new(
            Integer::from_i64(1_414_213),
            Integer::from_i64(1_000_000),
            ctx.run(),
        )?;
        let hi = Rational::new(
            Integer::from_i64(1_414_214),
            Integer::from_i64(1_000_000),
            ctx.run(),
        )?;
        for (endpoint, lower_bound) in [(lo, false), (hi, true)] {
            let mut area = integrate_real(ctx, body, &endpoint, &rat(2), 31)?.expect("first panel");
            for j in 2..8 {
                let panel =
                    integrate_real(ctx, body, &rat(j), &rat(j + 1), 31)?.expect("certified panel");
                area = area.add(&panel, 44)?;
            }
            let (lo, hi) = direct.subtract(&area, 44)?.enclosure();
            assert!(if lower_bound {
                hi >= rat(0)
            } else {
                lo <= tail
            });
        }
        let singular = parse(ctx, "1/(x^2-2)^2");
        let unknown = definite(ctx, singular, "(a,∞)")?;
        assert!(!ctx.is_complete(unknown, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: logarithmic keyhole and improper-endpoint checks"]
fn keyhole_branch_and_simple_indentation() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (input, bounds, expected) in [
            ("log(x)/(1+x^4)", "(0,∞)", "-pi^2*sqrt(2)/16"),
            ("log(abs(x))/(1+x^4)", "(-∞,∞)", "-pi^2*sqrt(2)/8"),
            ("log(abs((x-1)*(x+1)))/(1+x^2)", "(-∞,∞)", "pi*log(2)"),
            ("log(abs(x^2-2))/(1+x^2)", "(-∞,∞)", "pi*log(3)"),
            ("log(x^2+1)/(1+x^2)^2", "(-∞,∞)", "pi*(log(2)-1/2)"),
            ("log(1+(x-3)^2)/(1+(x-3)^2)", "(3,∞)", "pi*log(2)"),
            ("log(1+(x-3)^2)/(1+(x-3)^2)", "(3,-∞)", "-pi*log(2)"),
            (
                "log(abs(2*(x-1)^2/(x+1)))/(1+x^2)",
                "(-∞,∞)",
                "3*pi*log(2)/2",
            ),
            ("log(x)^2/(1+x^2)", "(0,∞)", "pi^3/8"),
            ("log(x^2)^2/(1+x^2)", "(0,∞)", "pi^3/2"),
            ("log(1/(x^2-6*x+9))^2/(1+(x-3)^2)", "(-∞,3)", "pi^3/2"),
            ("log(4*x^2)^2/(1+x^2)", "(0,∞)", "pi^3/2+pi*log(4)^2/2"),
            ("log(-x^2)^2/(1+x^2)", "(0,∞)", "0"),
            ("log(x)/(x^2-1)", "(0,∞)", "pi^2/4"),
            ("log(x)^2/(x-1)^2", "(0,∞)", "2*pi^2/3"),
            ("log(2*x)/(4*x^2-1)", "(0,∞)", "pi^2/8"),
            ("log(2*(x-3))/(1+(x-3)^2)^2", "(3,∞)", "pi*(log(2)-1)/4"),
            ("cos(2*(x-2))/(1+(x-2)^2)", "(-∞,2)", "pi*exp(-2)/2"),
            ("1/(1+(x-2)^4)", "(2,∞)", "pi*sqrt(2)/4"),
            ("cos(2*x+pi/3)/(1+x^2)", "(-∞,∞)", "pi*exp(-2)/2"),
            ("sin(-2*x+pi/3)/(1+x^2)", "(-∞,∞)", "sqrt(3)*pi*exp(-2)/2"),
            ("cos(sqrt(2)*x)/(1+x^2)", "(0,∞)", "pi*exp(-sqrt(2))/2"),
            ("sin(-sqrt(2)*x)/x", "(0,∞)", "-pi/2"),
            ("sin(x+pi/2)/(1+x^2)", "(0,∞)", "pi*exp(-1)/2"),
            ("cos(x-pi/2)/x", "(0,∞)", "pi/2"),
            ("cos(x+3*pi/2)/x", "(0,∞)", "pi/2"),
            ("sin(x+3*pi/2)/(1+x^2)", "(0,∞)", "-pi*exp(-1)/2"),
            ("sin(x)/x", "(0,∞)", "pi/2"),
            ("sin(x-1)/(x-1)", "(-∞,∞)", "pi"),
            ("exp(ⅈ*x)/(1+x^2)", "(-∞,∞)", "pi*exp(-1)"),
            ("1/(x+1)^2", "(∞,0)", "-1"),
        ] {
            let result = definite(ctx, parse(ctx, input), bounds)?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{input}: {}",
                text(ctx, result)
            );
            let delta =
                enclosed(ctx, result)?.subtract(&enclosed(ctx, parse(ctx, expected))?, 48)?;
            assert!(delta.contains_zero(), "{input}: {}", text(ctx, result));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: compare the two improper exponential tails"]
fn real_exponential_tails_report_the_growing_endpoint() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for n in [1, 2, 3] {
            let positive = parse(ctx, &format!("exp(2*x-3)*x^{n}/(1+x^4)"));
            let reflected = parse(ctx, &format!("exp(-2*x-3)*x^{n}/(1+x^4)"));
            for (source, bounds, witness) in [
                (positive, "(1,∞)", "improper_endpoint(∞, 0, ∞)"),
                (positive, "(-∞,∞)", "improper_endpoint(∞, 0, ∞)"),
                (
                    reflected,
                    "(-∞,-1)",
                    if n % 2 == 0 {
                        "improper_endpoint(-∞, 0, -∞)"
                    } else {
                        "improper_endpoint(-∞, 0, ∞)"
                    },
                ),
            ] {
                let value = definite(ctx, source, bounds)?;
                assert!(ctx.is_complete(value, Default::default())?);
                assert!(text(ctx, value).contains(witness), "{}", text(ctx, value));
            }
            // On the other side this integrand is absolutely convergent.
            let value = definite(ctx, positive, "(-∞,-1)")?;
            assert!(!text(ctx, value).contains("improper_endpoint"));
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: generated Fourier rays with coupled endpoint and residue terms"]
fn fourier_half_line_combines_rational_boundaries_and_residues() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for n in [1, 2, 3] {
            let odd = format!("-{n}*x/(1+x^2)-2*x*(x^2-3)/({n}*(1+x^2)^3)");
            let even = format!("-{n}/(1+x^2)-(6*x^2-2)/({n}*(1+x^2)^3)");
            for (input, reference) in [
                (
                    format!("cos({n}*x)*(1/(1+x^2)+{odd})"),
                    format!("pi*exp(-{n})/2+1/{n}"),
                ),
                (
                    format!("sin({n}*x)*(x/(1+x^2)+{even})"),
                    format!("pi*exp(-{n})/2-1"),
                ),
                (format!("cos({n}*x+1)*({odd})"), format!("cos(1)/{n}")),
                (format!("sin({n}*x)*(1/x+{even})"), "pi/2-1".to_owned()),
                (format!("sin(-{n}*x)*(1/x+{even})"), "1-pi/2".to_owned()),
            ] {
                let answer = definite(ctx, parse(ctx, &input), "(0,∞)")?;
                assert!(
                    ctx.is_complete(answer, Default::default())?,
                    "{input}: {}",
                    text(ctx, answer)
                );
                let delta =
                    enclosed(ctx, answer)?.subtract(&enclosed(ctx, parse(ctx, &reference))?, 44)?;
                assert!(delta.contains_zero(), "{input}: {}", text(ctx, answer));
            }
        }
        let divergent = parse(ctx, "cos(x)/(x-1)^2");
        assert!(!ctx.is_complete(definite(ctx, divergent, "(0,∞)")?, Default::default())?);
        let damped = parse(ctx, "exp(-2*x)*((1-2*x-x^2)/(1+x^2)^2-2*(1+x)/(1+x^2))");
        let value = enclosed(ctx, definite(ctx, damped, "(0,∞)")?)?;
        assert!(
            value
                .subtract(&enclosed(ctx, parse(ctx, "-1"))?, 44)?
                .contains_zero()
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified quadrature for damped Fourier rays"]
fn damped_fourier_rays_match_finite_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("a", "Reals")]);
        let x = parse(ctx, "x");
        let a = parse(ctx, "a");
        // R=(D²-4D+13)(1/(1+t²)). On the chart t>=0, |R|<=29.
        let density = "13/(1+t^2)+8*t/(1+t^2)^2+(6*t^2-2)/(1+t^2)^3";
        for (weight, t, bounds, panel, reference) in [
            ("cos(3*t)", "x", "(0,∞)", (0, 12), "2"),
            ("sin(3*t+1)", "a-x", "(-∞,a)", (-10, 2), "2*sin(1)+3*cos(1)"),
        ] {
            let input = parse(ctx, &format!("exp(-2*t)*{weight}*({density})"));
            let input = ctx.substitute(
                input,
                &[(parse(ctx, "t"), parse(ctx, t))],
                Default::default(),
            )?;
            let value = definite(ctx, input, bounds)?;
            assert!(
                ctx.is_complete(value, Default::default())?,
                "{}",
                text(ctx, value)
            );
            let specialize = |e| ctx.substitute(e, &[(a, parse(ctx, "2"))], Default::default());
            let value = enclosed(ctx, specialize(value)?)?;
            assert!(
                value
                    .subtract(&enclosed(ctx, parse(ctx, reference))?, 44)?
                    .contains_zero()
            );
            let lambda = verin_rewriting::binder::abstract_body(ctx, specialize(input)?, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                panic!("expected lambda");
            };
            let r = |n| Rational::from_integer(Integer::from_i64(n));
            let quadrature = integrate_real(ctx, body, &r(panel.0), &r(panel.1), 26)?
                .expect("certified finite panel");
            // The tail is <= 29*exp(-24)/2 < 15/2^24 (since e>2).
            let tail = r(15).divide(&r(1 << 24), ctx.run())?;
            let (lower, upper) = quadrature.subtract(&value, 42)?.enclosure();
            assert!(lower <= tail && upper >= tail.negate());
        }
        // Without damping the integral to a finite end oscillates without bound.
        let growing = definite(ctx, parse(ctx, "exp(2*x)*cos(3*x)"), "(0,∞)")?;
        assert!(text(ctx, growing).starts_with("no_limit("));
        for source in ["exp(-2*x)*cos(3*x)/(x-1)^2", "exp(-2*x)*cos(3*x)/(1+x^2)"] {
            assert!(
                !ctx.is_complete(
                    definite(ctx, parse(ctx, source), "(0,∞)")?,
                    Default::default()
                )?,
                "{source}"
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels around removable Fourier poles"]
fn removable_fourier_poles_match_finite_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let q = |n, d| Rational::new(Integer::from_i64(n), Integer::from_i64(d), ctx.run());
        for n in [1, 3, 5] {
            let f = parse(ctx, &format!("cos({n}*pi*x)/(x^2-1/4)"));
            let answer = definite(ctx, f, "(-∞,∞)")?;
            assert!(
                ctx.is_complete(answer, Default::default())?,
                "{}",
                text(ctx, answer)
            );
            let value = enclosed(ctx, answer)?;
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            // Evenness lets us integrate only the positive half-line. Skip
            // a strip of width 2/32 around the pole and use the mean
            // value bound |cos(nπx)| <= 4n |x-1/2| there. On x>=16 use 2/x².
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for (lo, hi) in [
                (rat(0), q(15, 32)?),
                (q(17, 32)?, rat(1)),
                (rat(1), rat(4)),
                (rat(4), rat(8)),
                (rat(8), rat(12)),
                (rat(12), rat(16)),
            ] {
                area = area.add(
                    &integrate_real(ctx, body, &lo, &hi, 30)?.expect("certified panel"),
                    44,
                )?;
            }
            let area = area.add(&area, 44)?;
            let error = q(16 * n, 31)?.add(&q(1, 4)?, ctx.run())?;
            let (lo, hi) = value.subtract(&area, 44)?.enclosure();
            assert!(lo <= error && hi >= error.negate(), "n={n}");
        }
        for f in ["cos(pi*x)/(x^2-1)", "cos(pi*x)/(x^2-1/4)^2"] {
            let result = definite(ctx, parse(ctx, f), "(-∞,∞)")?;
            assert!(
                !ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels around removable rational-log poles"]
fn rational_log_indentations_match_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let q = |n, d| Rational::new(Integer::from_i64(n), Integer::from_i64(d), ctx.run());
        for c in [1, 2, 3] {
            let f = parse(ctx, &format!("log((x^2+{c}^2)/(1+{c}^2))/(x^2-1)"));
            let exact = definite(ctx, f, "(-∞,∞)")?;
            let value = enclosed(ctx, exact)?;
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            // Evenness halves the work. Near x=1 the mean-value theorem
            // bounds the canceled logarithmic ratio by 1. Beyond 64 it
            // is bounded by 4 log(x)/x², with log(64)<5.
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for (lo, hi) in [(rat(0), q(31, 32)?), (q(33, 32)?, rat(2))]
                .into_iter()
                .chain((1..6).map(|j| (rat(1 << j), rat(2 << j))))
            {
                let panel = integrate_real(ctx, body, &lo, &hi, 28)?.expect("certified panel");
                area = area.add(&panel, 44)?;
            }
            let area = area.add(&area, 44)?;
            let error = q(7, 8)?;
            let (lo, hi) = value.subtract(&area, 44)?.enclosure();
            assert!(lo <= error && hi >= error.negate(), "c={c}");
            let reference = enclosed(ctx, parse(ctx, &format!("2*pi*arctan(1/{c})")))?;
            assert!(value.subtract(&reference, 44)?.contains_zero());
        }
        let source = parse(ctx, "log((4*x^2-1)/3)/(x^2-1)");
        let exact = definite(ctx, source, "(-∞,∞)")?;
        for (name, reference) in [("real_part", "pi^2"), ("imaginary_part", "-pi*log(3)")] {
            let head = ctx.registry().function(name).unwrap();
            let component = enclosed(ctx, ctx.construct(head, &[exact])?)?;
            assert!(
                component
                    .subtract(&enclosed(ctx, parse(ctx, reference))?, 44)?
                    .contains_zero()
            );
        }
        for f in ["log(-(x^2+1)/2)/(x^2-1)", "log((x^2+1)/2)/(x^2-1)^2"] {
            let exact = definite(ctx, parse(ctx, f), "(-∞,∞)")?;
            assert!(
                !ctx.is_complete(exact, Default::default())?,
                "{}",
                text(ctx, exact)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels and explicit tails for slow rational decay"]
fn vanishing_logarithms_supply_the_missing_decay() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        for (slope, angle) in [("1", "pi/6"), ("6/5", "arcsin(3/5)"), ("-1", "-pi/6")] {
            let f = parse(
                ctx,
                &format!("x*log((x^2+({slope})*x+1)/(x^2-({slope})*x+1))/(1+x^2)"),
            );
            let whole = enclosed(ctx, definite(ctx, f, "(-∞,∞)")?)?;
            let half = enclosed(ctx, definite(ctx, f, "(0,∞)")?)?;
            let expected = enclosed(ctx, parse(ctx, &format!("pi*({angle})")))?;
            assert!(
                half.subtract(&expected, 44)?.contains_zero(),
                "slope={slope}"
            );
            assert!(
                whole
                    .subtract(&expected.add(&expected, 44)?, 44)?
                    .contains_zero()
            );
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for (lo, hi) in std::iter::once((0, 1)).chain((0..6).map(|j| (1 << j, 2 << j))) {
                let panel =
                    integrate_real(ctx, body, &rat(lo), &rat(hi), 25)?.expect("certified panel");
                area = area.add(&panel, 44)?;
            }
            // Above 64, the difference of the two logarithms is bounded
            // by (2*|slope|*x)/(x²-|slope|*x+1) <= 5/x by the mean-value theorem.
            let err = Rational::new(Integer::from_i64(5), Integer::from_i64(64), ctx.run())?;
            let (lo, hi) = half.subtract(&area, 44)?.enclosure();
            assert!(lo <= err && hi >= err.negate());
        }
        let nonunit = parse(ctx, "x*log(2*(x^2+x+1)/(x^2-x+1))/(1+x^2)");
        assert!(!ctx.is_complete(definite(ctx, nonunit, "(-∞,∞)")?, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels next to two projective logarithmic branch points"]
fn projective_logarithmic_moments_agree_with_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        for a in [1, 3] {
            let f = parse(ctx, &format!("{a}*log(abs((x-{a})/(x+{a})))^2/(x^2+{a}^2)"));
            let exact = enclosed(ctx, definite(ctx, f, "(-∞,∞)")?)?;
            let reference = enclosed(ctx, parse(ctx, "pi^3/4"))?;
            assert!(exact.subtract(&reference, 44)?.contains_zero());
            let half = enclosed(ctx, definite(ctx, f, "(0,∞)")?)?;
            assert!(
                half.add(&half, 44)?
                    .subtract(&reference, 44)?
                    .contains_zero()
            );
            // Use the exact sign of the log argument on either side of
            // the branch point, so the Taylor checker sees a smooth log.
            let panel_body = |numerator| -> Result<Expr, Error> {
                let integrand = parse(
                    ctx,
                    &format!("{a}*log(({numerator})/(x+{a}))^2/(x^2+{a}^2)"),
                );
                let lambda = verin_rewriting::binder::abstract_body(ctx, integrand, &[x])?;
                let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                    unreachable!()
                };
                Ok(body)
            };
            let left = panel_body(format!("{a}-x"))?;
            let right = panel_body(format!("x-{a}"))?;
            let q = |n, d| Rational::new(Integer::from_i64(n * a), Integer::from_i64(d), ctx.run());
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            let mut add_panel = |lo: Rational, hi: Rational| -> Result<(), Error> {
                let body = if hi <= rat(a) { left } else { right };
                let panel = integrate_real(ctx, body, &lo, &hi, 25)?
                    .unwrap_or_else(|| panic!("uncertified panel {lo} to {hi}"));
                area = area.add(&panel, 44)?;
                Ok(())
            };
            add_panel(q(0, 1)?, q(1, 2)?)?;
            for j in 1..16 {
                let d = 1 << j;
                add_panel(q(d - 1, d)?, q(2 * d - 1, 2 * d)?)?;
                add_panel(q(2 * d + 1, 2 * d)?, q(d + 1, d)?)?;
            }
            add_panel(q(3, 2)?, q(2, 1)?)?;
            for j in 1..4 {
                add_panel(q(1 << j, 1)?, q(2 << j, 1)?)?;
            }
            // Evenness doubles the positive panels. In x/a, a strip
            // eps=2^-16 around 1 has weight bounded by (2-log|s|)^2.
            // Integrating this gives a total <4*226*eps for both strips.
            // Beyond 16, |log((y-1)/(y+1))| <= 4/y, so both tails
            // contribute at most 32/(3*16^3). Together these are <1/32.
            let estimate = area.add(&area, 44)?;
            let err = Rational::new(Integer::ONE, Integer::from_i64(32), ctx.run())?;
            let (lo, hi) = exact.subtract(&estimate, 44)?.enclosure();
            assert!(lo <= err && hi >= err.negate(), "a={a}");
        }
        let principal = parse(ctx, "log((x-1)/(x+1))^2/(1+x^2)");
        let exact = definite(ctx, principal, "(-∞,∞)")?;
        for (name, reference) in [("real_part", "-pi^3/4"), ("imaginary_part", "0")] {
            let head = ctx.registry().function(name).unwrap();
            let v = enclosed(ctx, ctx.construct(head, &[exact])?)?;
            assert!(
                v.subtract(&enclosed(ctx, parse(ctx, reference))?, 44)?
                    .contains_zero()
            );
        }
        let bad = parse(ctx, "log(abs((x-1)/(x+1)))^2/(x+1)^2");
        assert!(!ctx.is_complete(definite(ctx, bad, "(-∞,∞)")?, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels for a logarithmic weight supplying tail decay"]
fn projective_logarithmic_weights_can_supply_all_tail_decay() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for a in [1, 3] {
            let f = parse(ctx, &format!("log(abs((x-{a})/(x+{a})))^2"));
            let exact = enclosed(ctx, definite(ctx, f, "(0,∞)")?)?;
            let reference = enclosed(ctx, parse(ctx, &format!("{a}*pi^2")))?;
            assert!(exact.subtract(&reference, 44)?.contains_zero());
            let whole = enclosed(ctx, definite(ctx, f, "(-∞,∞)")?)?;
            assert!(whole.subtract(&exact.add(&exact, 44)?, 44)?.contains_zero());
            let body = |numerator: &str| -> Result<Expr, Error> {
                let smooth = parse(ctx, &format!("log(({numerator})/(x+{a}))^2"));
                let lambda = verin_rewriting::binder::abstract_body(ctx, smooth, &[x])?;
                let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                    unreachable!()
                };
                Ok(body)
            };
            let q = |n, d| Rational::new(Integer::from_i64(a * n), Integer::from_i64(d), ctx.run());
            let left = body(&format!("{a}-x"))?;
            let right = body(&format!("x-{a}"))?;
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            let mut panel = |body, lo: Rational, hi: Rational| -> Result<(), Error> {
                let value =
                    integrate_real(ctx, body, &lo, &hi, 25)?.expect("certified smooth panel");
                area = area.add(&value, 44)?;
                Ok(())
            };
            panel(left, q(0, 1)?, q(1, 2)?)?;
            for j in 1..16 {
                let d = 1 << j;
                panel(left, q(d - 1, d)?, q(2 * d - 1, 2 * d)?)?;
                panel(right, q(2 * d + 1, 2 * d)?, q(d + 1, d)?)?;
            }
            panel(right, q(3, 2)?, q(2, 1)?)?;
            for j in 1..8 {
                panel(right, q(1 << j, 1)?, q(2 << j, 1)?)?;
            }
            // In y=x/a the tail past 256 is bounded by 16/y².
            // In the two strips within 2^-16 of y=1, the integrand
            // is at most (2-log|y-1|)^2; their total is below 1/128.
            let (lo, hi) = exact.subtract(&area, 44)?.enclosure();
            assert!(lo <= q(1, 8)? && hi >= Rational::ZERO);
        }
        let wrong_limit = parse(ctx, "log(abs(2*(x-1)/(x+1)))^2");
        assert!(!ctx.is_complete(definite(ctx, wrong_limit, "(-∞,∞)")?, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels for rays with a logarithmic endpoint"]
fn branch_endpoint_projective_rays_agree_with_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        for a in [1, 3] {
            let f = parse(ctx, &format!("{a}*log(x/(x+{a}))^2/(x^2+(x+{a})^2)"));
            let exact = enclosed(ctx, definite(ctx, f, "(0,∞)")?)?;
            let reference = enclosed(ctx, parse(ctx, "pi^3/16"))?;
            assert!(exact.subtract(&reference, 44)?.contains_zero());
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let q = |n, d| Rational::new(Integer::from_i64(n * a), Integer::from_i64(d), ctx.run());
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for j in -16_i32..4 {
                let bound = |i: i32| q(1 << i.max(0), 1 << (-i).max(0));
                let panel = integrate_real(ctx, body, &bound(j)?, &bound(j + 1)?, 24)?
                    .expect("certified bounded panel");
                area = area.add(&panel, 44)?;
            }
            // In y=x/a, bound the missing lower panel by integrating
            // (1-log y)^2 and the upper tail by integrating y^-4.
            // The former is <197/65536; the latter is 1/(3*16^3).
            let error = q(1, 256 * a)?;
            let (lo, hi) = area.subtract(&exact, 44)?.enclosure();
            assert!(lo <= error && hi >= error.negate());
        }
        for (f, bounds, expected) in [
            ("log(abs(x/(x+1)))^2/(x^2+(x+1)^2)", "(-∞,0)", "3*pi^3/16"),
            ("log(x/(x+1))^2/(x^2+(x+1)^2)", "(-∞,0)", "-5*pi^3/16"),
            ("log(x/(x+1))^2/(x^2+(x+1)^2)", "(-∞,-1)", "pi^3/16"),
            ("(2*x+1)*log(x/(x+1))/(x^2+(x+1)^2)^2", "(0,∞)", "-pi/4"),
        ] {
            let value = enclosed(ctx, definite(ctx, parse(ctx, f), bounds)?)?;
            assert!(
                value
                    .subtract(&enclosed(ctx, parse(ctx, expected))?, 44)?
                    .contains_zero()
            );
        }
        let survives = parse(ctx, "log(x/(x+1))^2/(x*(x+1))");
        assert!(!ctx.is_complete(definite(ctx, survives, "(0,∞)")?, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels for inversion-symmetric logarithmic weights"]
fn reciprocal_logarithmic_rays_agree_with_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let weight = "log((x^2+4)*(x^2+1/4)/(x^2+1)^2)";
        for (input, expected) in [
            (
                format!("{weight}*(1/(1+x^2)+x*(x^2-1)/(1+x^2)^3)"),
                "pi*log(9/8)",
            ),
            (
                format!("{weight}*(1/(1+x^2)+3*x*(x^2-1)/(1+x^2)^3)"),
                "pi*log(9/8)",
            ),
            ("log((x^2+4)/(1+4*x^2))*(x^2+x-1)/(1+x^2)^2".into(), "-pi/3"),
        ] {
            let f = parse(ctx, &input);
            let exact = enclosed(ctx, definite(ctx, f, "(0,∞)")?)?;
            let reference = enclosed(ctx, parse(ctx, expected))?;
            assert!(exact.subtract(&reference, 44)?.contains_zero(), "{input}");
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for (lo, hi) in std::iter::once((0, 1)).chain((0..6).map(|j| (1 << j, 2 << j))) {
                let panel =
                    integrate_real(ctx, body, &rat(lo), &rat(hi), 29)?.expect("certified panel");
                area = area.add(&panel, 44)?;
            }
            // For x >= 64 all three original integrands are bounded in
            // magnitude by 4/x²: the first log is below 1, and the last
            // has magnitude below log(4) < 2.
            let err = Rational::new(Integer::ONE, Integer::from_i64(16), ctx.run())?;
            let (lo, hi) = exact.subtract(&area, 44)?.enclosure();
            assert!(lo <= err && hi >= err.negate(), "{input}");
        }
        // An antisymmetric rational factor would fold to zero, but the
        // original simple pole at 1 makes the integral divergent.
        let singular = parse(ctx, &format!("{weight}*x/((x^2-1)*(x^2+1))"));
        assert!(!ctx.is_complete(definite(ctx, singular, "(0,∞)")?, Default::default())?);
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent certified quadrature across rational logarithm cuts"]
fn principal_rational_logarithm_agrees_with_piecewise_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let body = |source: &str| -> Result<Expr, Error> {
            let lambda = verin_rewriting::binder::abstract_body(ctx, parse(ctx, source), &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            Ok(body)
        };
        let input = parse(ctx, "log((x^2-1)/(x^2+4))/(1+x^2)");
        let result = definite(ctx, input, "(-∞,∞)")?;
        assert!(ctx.is_complete(result, Default::default())?);
        let projection = |name| ctx.construct(ctx.registry().function(name).unwrap(), &[result]);
        let r = |n| Rational::from_integer(Integer::from_i64(n));
        let one = r(1);
        let delta = r(1 << 16).reciprocal()?;
        let panel = |source, a: &Rational, b: &Rational| {
            Ok::<_, Error>(integrate_real(ctx, body(source)?, a, b, 27)?.expect("certified panel"))
        };
        let inside = "log((1-x^2)/(x^2+4))/(1+x^2)";
        let outside = "log((x^2-1)/(x^2+4))/(1+x^2)";
        let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
        for j in 0..16 {
            let large = r(1_i64 << j).reciprocal()?;
            let small = r(2_i64 << j).reciprocal()?;
            let low = panel(
                inside,
                &one.subtract(&large, ctx.run())?,
                &one.subtract(&small, ctx.run())?,
            )?;
            let high = panel(
                outside,
                &one.add(&small, ctx.run())?,
                &one.add(&large, ctx.run())?,
            )?;
            area = area.add(&low, 44)?.add(&high, 44)?;
        }
        for j in 1..5 {
            area = area.add(&panel(outside, &r(1_i64 << j), &r(2_i64 << j))?, 44)?;
        }
        let area = area.add(&area, 44)?;
        // For |x-1|=s<=delta, the ratio's magnitude is at least s/6
        // and at most one. Beyond 32 use |log(1-5/(x²+4))|<=10/x².
        let omitted = r(4 * 19)
            .multiply(&delta, ctx.run())?
            .add(&r(20).divide(&r(3 * 32_i64.pow(3)), ctx.run())?, ctx.run())?;
        let (lo, hi) = enclosed(ctx, projection("real_part")?)?
            .subtract(&area, 44)?
            .enclosure();
        assert!(lo <= Rational::ZERO && hi >= omitted.negate());
        let cut = panel("pi/(1+x^2)", &r(-1), &one)?;
        assert!(
            enclosed(ctx, projection("imaginary_part")?)?
                .subtract(&cut, 44)?
                .contains_zero()
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels near a logarithmic branch point"]
fn monomial_logarithm_agrees_with_inverted_tail_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let r = |n| Rational::from_integer(Integer::from_i64(n));
        let dyadic = |n| r(1_i64 << n).reciprocal().unwrap();
        for n in [2, 3] {
            let input = parse(ctx, &format!("log(x^{n})^2/(1+x^2)"));
            let lambda = verin_rewriting::binder::abstract_body(ctx, input, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                panic!("expected lambda");
            };
            let result = enclosed(ctx, definite(ctx, input, "(0,∞)")?)?;
            let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
            for j in 0..20 {
                let piece = integrate_real(ctx, body, &dyadic(j + 1), &dyadic(j), 30)?
                    .expect("certified panel");
                area = area.add(&piece, 44)?;
                // Under x=1/t the tail contributes the identical panel.
                area = area.add(&piece, 44)?;
            }
            // On each omitted part use n² log²(t). At δ=2^-20 its
            // integral is n²δ(log²δ-2logδ+2) <= n²δ(400+40+2).
            let error = dyadic(20).multiply(&r(2 * n * n * 442), ctx.run())?;
            let (lo, hi) = result.subtract(&area, 44)?.enclosure();
            assert!(lo <= error && hi >= Rational::ZERO);
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: algebraic root isolation and logarithmic semicircle moments"]
fn rational_logarithm_scales_with_cauchy_pole() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for (a, b, c) in [(1, 2, 1), (1, 3, 2), (3, 2, 1), (2, 3, 3)] {
            let source = format!("log((x^2+{})/(x^2+{}))/(x^2+{})", a * a, b * b, c * c);
            let result = definite(ctx, parse(ctx, &source), "(-∞,∞)")?;
            assert!(ctx.is_complete(result, Default::default())?, "{source}");
            let reference = parse(ctx, &format!("2*pi/{c}*log({}/{})", a + c, b + c));
            assert!(
                enclosed(ctx, result)?
                    .subtract(&enclosed(ctx, reference)?, 48)?
                    .contains_zero(),
                "{source}: {}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: principal-branch keyhole against known real and imaginary moments"]
fn principal_log_on_the_negative_ray_keeps_its_imaginary_part() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let input = parse(ctx, "log(x)/(1+x^4)");
        for (bounds, real) in [
            ("(-∞,0)", "-pi^2*sqrt(2)/16"),
            ("(-∞,∞)", "-pi^2*sqrt(2)/8"),
        ] {
            let result = definite(ctx, input, bounds)?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            for (projection, expected) in
                [("real_part", real), ("imaginary_part", "pi^2*sqrt(2)/4")]
            {
                let part =
                    ctx.construct(ctx.registry().function(projection).unwrap(), &[result])?;
                let difference =
                    enclosed(ctx, part)?.subtract(&enclosed(ctx, parse(ctx, expected))?, 48)?;
                assert!(
                    difference.contains_zero(),
                    "{projection}: {}",
                    text(ctx, result)
                );
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified panels down to the logarithmic endpoint"]
fn logarithmic_weight_agrees_with_certified_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let input = parse(ctx, "log(x)/(1+x^4)");
        let result = enclosed(ctx, definite(ctx, input, "(0,∞)")?)?;
        let lambda = verin_rewriting::binder::abstract_body(ctx, input, &[x])?;
        let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
            panic!("expected lambda");
        };
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let dyadic = |n: i32| {
            if n < 0 {
                rat(1 << -n).reciprocal().unwrap()
            } else {
                rat(1 << n)
            }
        };
        let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
        for n in -15..4 {
            let panel = integrate_real(ctx, body, &dyadic(n), &dyadic(n + 1), 27)?
                .expect("certified logarithmic panel");
            area = area.add(&panel, 44)?;
        }
        // At 0 use |log(x)|; at infinity use log(x)/x^4.
        // Bound log(2) by 1 in each integrated tail bound.
        let small = rat(16).multiply(&dyadic(-15), ctx.run())?;
        let large = rat(13).divide(&rat(9 * 4096), ctx.run())?;
        let error = small.add(&large, ctx.run())?;
        let (low, high) = area.subtract(&result, 44)?.enclosure();
        assert!(low <= error && high >= error.negate());
        Ok(())
    });
}

#[test]
#[ignore = "slow: enclose the keyhole with an interior removable pole"]
fn a_removable_logarithmic_pole_agrees_with_certified_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let input = parse(ctx, "log(x)/(x^2-1)");
        let result = enclosed(ctx, definite(ctx, input, "(0,∞)")?)?;
        let lambda = verin_rewriting::binder::abstract_body(ctx, input, &[parse(ctx, "x")])?;
        let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
            panic!("expected lambda");
        };
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        let dyadic = |n: i32| {
            if n < 0 {
                rat(1 << -n).reciprocal().unwrap()
            } else {
                rat(1 << n)
            }
        };
        let mut panels = (-15..-1)
            .chain(1..12)
            .map(|n| (dyadic(n), dyadic(n + 1)))
            .collect::<Vec<_>>();
        for n in -12..-1 {
            panels.push((
                rat(1).subtract(&dyadic(n + 1), ctx.run())?,
                rat(1).subtract(&dyadic(n), ctx.run())?,
            ));
        }
        for n in -12..0 {
            panels.push((
                rat(1).add(&dyadic(n), ctx.run())?,
                rat(1).add(&dyadic(n + 1), ctx.run())?,
            ));
        }
        let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
        for (a, b) in panels {
            let panel = integrate_real(ctx, body, &a, &b, 27)?.expect("certified bounded panel");
            area = area.add(&panel, 44)?;
        }
        // At zero bound by 2|log(x)|, at infinity by 2 log(x)/x²,
        // and across the pole use the mean value theorem to bound by 2.
        let endpoint = rat(32).multiply(&dyadic(-15), ctx.run())?;
        let pole = rat(4).multiply(&dyadic(-12), ctx.run())?;
        let tail = rat(26).multiply(&dyadic(-12), ctx.run())?;
        let error = endpoint.add(&pole, ctx.run())?.add(&tail, ctx.run())?;
        let (lo, hi) = area.subtract(&result, 44)?.enclosure();
        assert!(lo <= error && hi >= error.negate());
        // For q>0 change variable y=√q x. The original quadrature,
        // scaled by ±2/√q, encloses the two monomial logarithm rays.
        for q in [2, 3, 5] {
            for (arg, sign) in [(format!("{q}*x^2"), 1), (format!("1/({q}*x^2)"), -1)] {
                let input = parse(ctx, &format!("log({arg})/({q}*x^2-1)"));
                let result = enclosed(ctx, definite(ctx, input, "(0,∞)")?)?;
                let scale = enclosed(ctx, parse(ctx, &format!("{sign}*sqrt({q})/2")))?;
                let (lo, hi) = area
                    .subtract(&result.multiply(&scale, 44, ctx.run())?, 44)?
                    .enclosure();
                assert!(lo <= error && hi >= error.negate(), "q={q}, sign={sign}");
            }
        }
        for invalid in [
            "log(-2*x^2)/(2*x^2-1)",
            "log(2*x^2)/(3*x^2-1)",
            "log(2*x^2)/(2*x^2-1)^2",
        ] {
            let result = definite(ctx, parse(ctx, invalid), "(0,∞)")?;
            assert!(
                !ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independently enclose both sides of a logarithmic branch point"]
fn rational_logarithmic_weight_agrees_with_certified_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let exact = definite(ctx, parse(ctx, "log(abs(x^2-1))/(1+x^2)"), "(-∞,∞)")?;
        let value = enclosed(ctx, exact)?;
        let x = parse(ctx, "x");
        let body = |source| {
            let lambda = verin_rewriting::binder::abstract_body(ctx, parse(ctx, source), &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                panic!("expected lambda")
            };
            Ok::<_, Error>(body)
        };
        let interior = body("log(1-x^2)/(1+x^2)")?;
        let exterior = body("log(x^2-1)/(1+x^2)")?;
        let r = |n| Rational::from_integer(Integer::from_i64(n));
        let eps = r(4096).reciprocal()?;
        let run = ctx.run();
        let mut sum = Ball::from_integer(&Integer::ZERO, 44)?;
        let mut add = |body, a: &Rational, b: &Rational| -> Result<(), Error> {
            let area = integrate_real(ctx, body, a, b, 29)?.expect("certified logarithmic panel");
            sum = sum.add(&area, 44)?;
            Ok(())
        };
        for n in 1..=12 {
            let a = r(1 << (n - 1)).reciprocal()?;
            let b = r(1_i64 << n).reciprocal()?;
            add(interior, &r(1).subtract(&a, run)?, &r(1).subtract(&b, run)?)?;
            add(exterior, &r(1).add(&b, run)?, &r(1).add(&a, run)?)?;
            add(exterior, &r(1 << n), &r(1 << (n + 1)))?;
        }
        let two = Ball::from_integer(&Integer::from_i64(2), 44)?;
        let (lo, hi) = sum
            .multiply(&two, 44, run)?
            .subtract(&value, 44)?
            .enclosure();
        // On the omitted branch interval use |log|x-1||+2;
        // on the tail use 2 log(x)/x². Double both for evenness.
        let error = r(60)
            .multiply(&eps, run)?
            .add(&r(56).divide(&r(8192), run)?, run)?;
        assert!(lo <= error && hi >= error.negate());
        Ok(())
    });
}

#[test]
#[ignore = "slow: symbolic Fourier transform and independent finite panels"]
fn symbolic_sine_with_either_decay_matches_finite_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("omega", "Reals")]);
        let x = parse(ctx, "x");
        let omega = parse(ctx, "omega");
        for power in [1, 2] {
            let source = parse(ctx, &format!("x*sin(omega*x)/(1+x^2)^{power}"));
            let answer = definite(ctx, source, "(0,∞)")?;
            assert!(ctx.is_complete(answer, Default::default())?);
            let rat = |n| Rational::from_integer(Integer::from_i64(n));
            for n in [-2_i64, 0, 3] {
                let at = |v| {
                    ctx.substitute(
                        v,
                        &[(omega, parse(ctx, &n.to_string()))],
                        Default::default(),
                    )
                };
                let value = enclosed(ctx, at(answer)?)?;
                let lambda = verin_rewriting::binder::abstract_body(ctx, at(source)?, &[x])?;
                let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                    unreachable!()
                };
                let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
                for j in 0..4 {
                    let panel = integrate_real(ctx, body, &rat(4 * j), &rat(4 * j + 4), 30)?
                        .expect("certified finite panel");
                    area = area.add(&panel, 44)?;
                }
                let tail = if n == 0 {
                    assert!(value.contains_zero());
                    rat(0)
                } else if power == 1 {
                    // One integration by parts and monotone decrease of
                    // R=x/(1+x²) gives 2*R(16)/|omega|.
                    Rational::new(
                        Integer::from_i64(32),
                        Integer::from_i64(257 * n.abs()),
                        ctx.run(),
                    )?
                } else {
                    // Absolute bound by x^-3 on x>=16.
                    rat(512).reciprocal()?
                };
                let (lo, hi) = value.subtract(&area, 44)?.enclosure();
                assert!(lo <= tail && hi >= tail.negate());
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certify the two Fourier projections at signed frequencies"]
fn symbolic_whole_line_affine_waves_match_quadrature() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals"), ("omega", "Reals"), ("phi", "Reals")]);
        let x = parse(ctx, "x");
        let omega = parse(ctx, "omega");
        let phi = parse(ctx, "phi");
        let source = |wave: &str| parse(ctx, &format!("(1+x)*{wave}/(1+x^2)^2"));
        let complex = definite(ctx, source("exp(I*(omega*x+phi))"), "(-∞,∞)")?;
        assert!(
            ctx.is_complete(complex, Default::default())?,
            "{}",
            text(ctx, complex)
        );
        let rat = |n| Rational::from_integer(Integer::from_i64(n));
        for (mode, component) in [("cos", "real_part"), ("sin", "imaginary_part")] {
            let f = source(&format!("{mode}(omega*x+phi)"));
            let exact = definite(ctx, f, "(-∞,∞)")?;
            assert!(
                ctx.is_complete(exact, Default::default())?,
                "{}",
                text(ctx, exact)
            );
            let function = ctx.registry().function(component).unwrap();
            let projected = ctx.construct(function, &[complex])?;
            for n in [-2_i64, 0, 3] {
                let at = |e| {
                    ctx.substitute(
                        e,
                        &[(omega, parse(ctx, &n.to_string())), (phi, parse(ctx, "1"))],
                        Default::default(),
                    )
                };
                let value = enclosed(ctx, at(exact)?)?;
                assert!(
                    value
                        .subtract(&enclosed(ctx, at(projected)?)?, 44)?
                        .contains_zero()
                );
                let lambda = verin_rewriting::binder::abstract_body(ctx, at(f)?, &[x])?;
                let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                    unreachable!()
                };
                let mut area = Ball::from_integer(&Integer::ZERO, 44)?;
                for j in -4..4 {
                    let panel = integrate_real(ctx, body, &rat(4 * j), &rat(4 * j + 4), 30)?
                        .expect("certified panel");
                    area = area.add(&panel, 44)?;
                }
                // Both omitted tails are bounded by integrating 2/|x|³.
                let tail = rat(128).reciprocal()?;
                let (lo, hi) = value.subtract(&area, 44)?.enclosure();
                assert!(lo <= tail && hi >= tail.negate(), "{mode}, omega={n}");
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: Fourier transforms of rational functions with scaled poles"]
fn fourier_residue_scales_with_the_pole_and_frequency() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        for a in [1, 2, 3] {
            for k in [-2_i32, 1, 3] {
                for (phase, scale, norm) in [("0", "1", "1"), ("pi/3", "sqrt(2)", "1/2")] {
                    let source = format!("cos(({k})*{scale}*x+{phase})/(x^2+{})", a * a);
                    let result = definite(ctx, parse(ctx, &source), "(-∞,∞)")?;
                    let expected = parse(
                        ctx,
                        &format!("({norm})*pi*exp(-{}*{scale})/{a}", a * k.abs()),
                    );
                    assert!(
                        enclosed(ctx, result)?
                            .subtract(&enclosed(ctx, expected)?, 48)?
                            .contains_zero(),
                        "{source}"
                    );
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: independent quadrature of logarithmic rays after Hermite reduction"]
fn logarithmic_ray_reduces_a_rational_derivative_to_a_keyhole() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let q = |n| Rational::from_integer(Integer::from_i64(n));
        for a in [2, 3, 4] {
            let ratio = format!("(x+{a})/(x+{})", a + 1);
            let density = "(1-2*x-x^2)/(1+x^2)^2";
            let source = parse(ctx, &format!("({density})*log({ratio})"));
            let result = definite(ctx, source, "(0,∞)")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let lambda = verin_rewriting::binder::abstract_body(ctx, source, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let panel = integrate_real(ctx, body, &q(0), &q(64), 25)?.expect("certified panel");
            // For x >= 64, |g'| <= 2/x² and |log(1+1/(x+a))| <= 1/x.
            let tail = q(64 * 64).reciprocal()?;
            let (lo, hi) = enclosed(ctx, result)?.subtract(&panel, 42)?.enclosure();
            assert!(lo <= tail && hi >= Rational::ZERO);
            let negative = definite(
                ctx,
                parse(ctx, &format!("({density})*log(-({ratio}))")),
                "(0,∞)",
            )?;
            let im = ctx.construct(
                ctx.registry().function("imaginary_part").unwrap(),
                &[negative],
            )?;
            assert!(
                enclosed(ctx, im)?
                    .subtract(&enclosed(ctx, parse(ctx, "-pi"))?, 44)?
                    .contains_zero()
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified original-integrand panels for repeated logarithmic boundary reduction"]
fn logarithmic_rays_lower_powers_and_keep_integrable_branch_points() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let q = |n| Rational::from_integer(Integer::from_i64(n));
        let panel = |f, a: &Rational, b: &Rational| {
            let lambda = verin_rewriting::binder::abstract_body(ctx, f, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            integrate_real(ctx, body, a, b, 24)?.ok_or_else(|| {
                Error::new(
                    ErrorKind::Internal,
                    format!(
                        "expected a certified panel from {a} to {b}: {}",
                        text(ctx, f)
                    ),
                )
            })
        };
        for a in [2, 3] {
            let s = 2 * a + 1;
            let p = a * (a + 1);
            let f = parse(
                ctx,
                &format!(
                    "(2*x^4+{}*x^3+{}*x^2-{}*x-{})*log((x+{a})/(x+{}))^2/(1+x^2)^3",
                    4 * s,
                    6 * p - 6,
                    4 * s,
                    2 * p,
                    a + 1
                ),
            );
            let result = definite(ctx, f, "(0,∞)")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let integral = panel(f, &q(0), &q(64))?;
            // For x>=64 the rational factor is bounded by 4/x²
            // and |log(A)| <= 1/x, so use 2/64³ for the tail.
            let tail = q(2).divide(&q(64_i64.pow(3)), ctx.run())?;
            let (lo, hi) = enclosed(ctx, result)?.subtract(&integral, 42)?.enclosure();
            assert!(lo <= tail && hi >= tail.negate());
        }
        let density = "(1+2*x-x^2)/(1+x^2)^2";
        let ratio = "(x-1)/(x+2)";
        let f = parse(ctx, &format!("({density})*log(abs({ratio}))"));
        let result = definite(ctx, f, "(0,∞)")?;
        assert!(
            ctx.is_complete(result, Default::default())?,
            "{}",
            text(ctx, result)
        );
        let delta = q(1024).reciprocal()?;
        let left_f = parse(ctx, &format!("({density})*log((1-x)/(x+2))"));
        let right_f = parse(ctx, &format!("({density})*log({ratio})"));
        let mut area = panel(right_f, &q(2), &q(64))?;
        for j in 0..10 {
            let outer = q(1 << j).reciprocal()?;
            let inner = q(2 << j).reciprocal()?;
            let left = panel(
                left_f,
                &q(1).subtract(&outer, ctx.run())?,
                &q(1).subtract(&inner, ctx.run())?,
            )?;
            let right = panel(
                right_f,
                &q(1).add(&inner, ctx.run())?,
                &q(1).add(&outer, ctx.run())?,
            )?;
            area = area.add(&left, 42)?.add(&right, 42)?;
        }
        // On |x-1|<=delta, |R|<=2 and |log(A)|<= -log|x-1|+log(4).
        // For x>=64, |R|<=2/x² and |log(A)|<=4/x.
        let omitted = q(52)
            .multiply(&delta, ctx.run())?
            .add(&q(4).divide(&q(64 * 64), ctx.run())?, ctx.run())?;
        let (lo, hi) = enclosed(ctx, result)?.subtract(&area, 42)?.enclosure();
        assert!(lo <= omitted && hi >= omitted.negate());
        let principal = definite(
            ctx,
            parse(ctx, &format!("({density})*log({ratio})")),
            "(0,∞)",
        )?;
        let im = ctx.construct(
            ctx.registry().function("imaginary_part").unwrap(),
            &[principal],
        )?;
        assert!(
            enclosed(ctx, im)?
                .subtract(&enclosed(ctx, parse(ctx, "pi"))?, 44)?
                .contains_zero()
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: certified original-integrand panels for whole-line squared logarithms"]
fn whole_line_logarithmic_powers_reduce_to_rational_residues() {
    with_plain_ctx(|ctx| {
        declare(ctx, &[("x", "Reals")]);
        let x = parse(ctx, "x");
        let q = |n| Rational::from_integer(Integer::from_i64(n));
        for a in [2, 3] {
            let numerator = format!(
                "-x^6+{}*x^4+{}*x^2+{}",
                8 - 6 * a,
                6 * a - 3 - 5 * a * a,
                a * a
            );
            let source = parse(
                ctx,
                &format!("({numerator})*log((x^2+x+{a})/(x^2-x+{a}))^2/(1+x^2)^4"),
            );
            let result = definite(ctx, source, "(-∞,∞)")?;
            assert!(
                ctx.is_complete(result, Default::default())?,
                "{}",
                text(ctx, result)
            );
            let lambda = verin_rewriting::binder::abstract_body(ctx, source, &[x])?;
            let NodeView::Lambda { body, .. } = ctx.view(lambda)? else {
                unreachable!()
            };
            let mut panel =
                integrate_real(ctx, body, &q(0), &q(1), 27)?.expect("certified panel [0,1]");
            for j in 0..6 {
                let next = integrate_real(ctx, body, &q(1 << j), &q(2 << j), 27)?
                    .unwrap_or_else(|| panic!("certified panel for a={a}, j={j}"));
                panel = panel.add(&next, 42)?;
            }
            // For |x|>=64 the rational factor is bounded by 2/x²,
            // and the absolute logarithm by 3/|x|. The two tails
            // therefore sum to at most 12/64³ in absolute value.
            let bound = q(12).divide(&q(64_i64.pow(3)), ctx.run())?;
            let (lo, hi) = enclosed(ctx, result)?
                .subtract(&panel.add(&panel, 42)?, 42)?
                .enclosure();
            assert!(lo <= bound && hi >= bound.negate(), "a={a}: {lo}..{hi}");
        }
        Ok(())
    });
}
