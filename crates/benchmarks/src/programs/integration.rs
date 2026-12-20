//! SymPy's benchmark suite: the polynomial and rational integrands of
//! `benchmarks/integrate.py` and `benchmarks/manualintegrate.py`. The
//! integrands are built in setup, as the originals build them in `setup`;
//! the measured region is `integrate`.

use verin::*;

use super::{symbol, text};
use crate::session::Session;

fn parse(ctx: &Ctx<'_>, source: &str) -> Result<Expr, Error> {
    ctx.parse(source, ParseOptions::default())
}

fn integrate_measured(session: &Session<'_, '_>, integrand: Expr) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = symbol(ctx, "x")?;
    let result = session
        .measure(|| ctx.force(ctx.integrate(integrand, x, IntegrateOptions::default())?))?;
    text(ctx, result)
}

/// `Add(*[(k + 1)*x**k for k in range(degree)]) + (x + 3)**5*(2*x - 1)**4`.
fn polynomial(session: &Session<'_, '_>, degree: usize) -> Result<String, Error> {
    let mut source = String::new();
    for k in 0..degree {
        source.push_str(&format!("{}*x**{k} + ", k + 1));
    }
    source.push_str("(x + 3)**5*(2*x - 1)**4");
    let integrand = parse(session.ctx(), &source)?;
    integrate_measured(session, integrand)
}

pub fn polynomial_degree_10(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 10)
}

pub fn polynomial_degree_30(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 30)
}

pub fn polynomial_degree_60(session: &Session<'_, '_>) -> Result<String, Error> {
    polynomial(session, 60)
}

/// `log(Add(*[exp(i*x) for i in range(1)])).diff(x)`, which is 0.
pub fn risch_logarithm_of_one(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "0")?;
    integrate_measured(session, integrand)
}

/// `Add(*[log(x)**i for i in range(1)])`, which is 1.
pub fn risch_powers_of_logarithm_one(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "1")?;
    integrate_measured(session, integrand)
}

/// `1 / (a + b*x**2)` with complex `a`, `b`, `x`.
pub fn rational_quadratic(session: &Session<'_, '_>) -> Result<String, Error> {
    let integrand = parse(session.ctx(), "1/(a + b*x**2)")?;
    integrate_measured(session, integrand)
}

fn hermite_repeated_denominator(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let input = parse(ctx, "1/(x^2 + 1)^2")?;
    let x = symbol(ctx, "x")?;
    let options = IntegrateOptions {
        method: IntegrateMethod::Hermite,
        ..Default::default()
    };
    let output = session.measure(|| ctx.integrate(input, x, options))?;
    text(ctx, output)
}

fn declared(ctx: &Ctx<'_>, name: &str, domain: &str) -> Result<Expr, Error> {
    ctx.symbol(
        name,
        SymbolOptions {
            domain: Some(parse(ctx, domain)?),
            ..Default::default()
        },
    )
}

fn checked_real_primitive(
    session: &Session<'_, '_>,
    x: Expr,
    source: &str,
) -> Result<String, Error> {
    checked_primitive_with(session, x, source, IntegrateOptions::default())
}

fn checked_primitive_with(
    session: &Session<'_, '_>,
    x: Expr,
    source: &str,
    options: IntegrateOptions,
) -> Result<String, Error> {
    let ctx = session.ctx();
    let f = parse(ctx, source)?;
    let result = session.measure(|| ctx.force(ctx.integrate(f, x, options)?))?;
    let check = ctx
        .registry()
        .checkers(ctx.operation("integrate").expect("registered operation"))[0];
    if ctx.is_complete(result, IsCompleteOptions::default())?
        && check(ctx, &[Value::Expr(f), Value::Expr(x)], &Value::Expr(result))?
            <= EvidenceLevel::NumericallyChecked
    {
        Ok("complete, checked derivative".into())
    } else {
        Err(Error::new(
            ErrorKind::Internal,
            format!("the primitive for {source} is incomplete or did not pass differentiation"),
        ))
    }
}

fn nested_radical<const CUBED: bool>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_real_primitive(
        session,
        x,
        if CUBED {
            "(2*x + 3 + sqrt(4*x + 5))^(3/2)"
        } else {
            "sqrt(x + sqrt(x))"
        },
    )
}

fn linear_radical<const FRACTIONAL: bool>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    if FRACTIONAL {
        declared(session.ctx(), "a", "Reals")?;
        checked_real_primitive(session, x, "sqrt((a-x)/(a+x))/x")
    } else {
        checked_real_primitive(session, x, "(5*x^3+4)/sqrt(2+3*x)")
    }
}

fn symbolic_quadratic_radical<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    for p in ["a", "b", "c", "d", "e"] {
        declared(session.ctx(), p, "Reals")?;
    }
    checked_real_primitive(
        session,
        x,
        [
            "1/sqrt(a+b*x+c*x^2)",
            "(d+e*x)/sqrt(a+b*x+c*x^2)",
            "1/(a*x^2+b*x+c)^(5/2)",
        ][I],
    )
}

fn bondarenko_radical<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_real_primitive(
        session,
        x,
        [
            "1/(sqrt(1+x)*(x+sqrt(1+sqrt(1+x))))",
            "x/(x+sqrt(1-sqrt(1+x)))",
        ][I],
    )
}

fn nested_tower<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(
        session.ctx(),
        "x",
        if matches!(I, 9 | 15 | 16 | 17 | 19) {
            "PositiveReals"
        } else {
            "Reals"
        },
    )?;
    checked_real_primitive(
        session,
        x,
        [
            "(1+x*exp(x))*exp(exp(x))",
            "log(1+log(1+exp(x)))+x*exp(x)/((1+exp(x))*(1+log(1+exp(x))))",
            "(1-x*exp(x)/(1+exp(x))^2)*exp(1/(1+exp(x)))",
            "log(1+exp(x)+exp(x^2))+x*(exp(x)+2*x*exp(x^2))/(1+exp(x)+exp(x^2))",
            "(1-x*exp(x)/((1+exp(x))*(1+log(1+exp(x)))^2))*exp(1/(1+log(1+exp(x))))",
            "(1+x*(1+1/(2*x)-1/(x*(1+log(x))^2)))*exp(x+log(x)/2+1/(1+log(x)))",
            "(log(1+exp(x))+1/(1+exp(x))^2)/(1+x)+log(1+x)*(exp(x)/(1+exp(x))-2*exp(x)/(1+exp(x))^3)",
            "(1+x*(1+(1/2-1/(1+log(1+exp(x)))^2)*exp(x)/(1+exp(x))))*exp(x+log(1+exp(x))/2+1/(1+log(1+exp(x))))",
            "(1+1/x)*log(x*exp(x))",
            "log(x+1)*log(x^2+2*x+1)/(1+x)",
            "1/(1+exp(2*exp(x)))-2*x*exp(x)*exp(exp(x))^2/(1+exp(2*exp(x)))^2",
            "log(1+2*exp(x)+exp(x)^2)*log(1+exp(x))*exp(x)/(1+exp(x))",
            "(log((1+x^2)*(1+exp(x)))-log(1+x^2)+log(1+exp(x)))*exp(x)/(1+exp(x))",
            "(1+x*(1+(1/2-1/(1+log(1+exp(exp(x))))^2)*exp(x)*exp(exp(x))/(1+exp(exp(x)))))*exp(x+log(1+exp(exp(x)))/2+1/(1+log(1+exp(exp(x)))))",
            "1/(1+exp(exp(x))+exp(exp(x)+log(1+exp(x))))-x*exp(x)*(exp(exp(x))+(1+1/(1+exp(x)))*exp(exp(x)+log(1+exp(x))))/(1+exp(exp(x))+exp(exp(x)+log(1+exp(x))))^2",
            "exp((log(x+1)*log(2+log(x+1))+1)/log(2+log(x+1)))*(log(x+1)*(1/(x+1)-1/((x+1)*(2+log(x+1))*log(2+log(x+1))^2))+1/(x+1))",
            "exp((log(x+1)*log(x+2)+1)/log(x+2))*(log(x+1)*(1/(x+1)-1/((x+2)*log(x+2)^2))+1/(x+1))",
            "exp((log(x+1)*log((x+1)*(x+2)^2)+log((x+1)*(x+2)^2)^2+2)/(2*log((x+1)*(x+2)^2)))*(1/(x+1)+log(x+1)*(1/(x+1)+1/(x+2)-(1/(x+1)+2/(x+2))/log((x+1)*(x+2)^2)^2))",
            "1/(1+exp(x+exp(x^2))+exp(x)*exp(exp(x^2)))-x*(1+2*x*exp(x^2))*(exp(x+exp(x^2))+exp(x)*exp(exp(x^2)))/(1+exp(x+exp(x^2))+exp(x)*exp(exp(x^2)))^2",
            "exp(1/log(1+log(x+1)^2)-log(1+log(x+1)^2)/2)*(1-2*log(x+1)^2/log(1+log(x+1)^2)^2)/((x+1)*(1+log(x+1)^2))",
        ][I],
    )
}

fn power_in_logarithmic_coordinate(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "2^log(x)/x",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn power_with_polynomial_rate(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "(2*x*log(2)*(1+x^2)-2*x)*2^(x^2)/(1+x^2)^2",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn algebraic_constant_exponential<const RATIONAL: bool>(
    session: &Session<'_, '_>,
) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        if RATIONAL {
            "exp(sqrt(2)/(1+x^2))*(1-x^2-2*sqrt(2)*x*(1+x+x^2)/(1+x^2))/(1+x^2)^2"
        } else {
            "(1+2*sqrt(2)*x^2+((1+sqrt(2))^2-3-2*sqrt(2))*x^7)*exp(sqrt(2)*x^2)"
        },
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn parameter_absolute_logarithm(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    declared(session.ctx(), "a", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "log(abs(x^2-a^2))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn sparse_rational_risch_equation(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "x^128*(129*(1+x^2)^2-2*x^2)*exp(1/(1+x^2))/(1+x^2)^2",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_exponential_modes(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log(x)))*(exp(x)*log(x)^2+(exp(x)+2)*log(x)*(2-log(x)/(1+log(x))^2)/x)",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_independent_tower(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log(x)))*(((1+2*x)*exp(x)*exp(x^2)+exp(x))*log(x)^2+(exp(x)*exp(x^2)+exp(x)+2)*log(x)*(2-log(x)/(1+log(x))^2)/x)",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_growing_rate(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log(x*exp(exp(x)))))*(((1+exp(x))*exp(exp(x))*exp(x)+exp(x))*log(x*exp(exp(x)))^2+(exp(exp(x))*exp(x)+exp(x)+2)*log(x*exp(exp(x)))*(2-log(x*exp(exp(x)))/(1+log(x*exp(exp(x))))^2)*(1/x+exp(x)))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_resonant_exponential(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log(x*exp(1/(1+exp(x))))))*(((1-exp(x)/(1+exp(x))^2)*exp(1/(1+exp(x)))*exp(x)+exp(x))*log(x*exp(1/(1+exp(x))))^2+(exp(1/(1+exp(x)))*exp(x)+exp(x)+2)*log(x*exp(1/(1+exp(x))))*(2-log(x*exp(1/(1+exp(x))))/(1+log(x*exp(1/(1+exp(x)))))^2)*(1/x-exp(x)/(1+exp(x))^2))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_decaying_primitive_rate(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log((x+2)*exp(1/(1+log(x+1))))))*(((exp(1/(1+log(x+1)))*(1-1/(1+log(x+1)))+1)/(x+1))*log((x+2)*exp(1/(1+log(x+1))))^2+(exp(1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2)*log((x+2)*exp(1/(1+log(x+1))))*(2-log((x+2)*exp(1/(1+log(x+1))))/(1+log((x+2)*exp(1/(1+log(x+1)))))^2)*(1/(x+2)-1/((x+1)*(1+log(x+1))^2)))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_logarithmic_infinity(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log((x+2)*exp(x^2+1/(1+log(x+1))))))*((exp(x^2+1/(1+log(x+1)))*(2*x*(1+log(x+1))+(1-1/(1+log(x+1)))/(x+1))+1/(x+1))*log((x+2)*exp(x^2+1/(1+log(x+1))))^2+(exp(x^2+1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2)*log((x+2)*exp(x^2+1/(1+log(x+1))))*(2-log((x+2)*exp(x^2+1/(1+log(x+1))))/(1+log((x+2)*exp(x^2+1/(1+log(x+1)))))^2)*(1/(x+2)+2*x-1/((x+1)*(1+log(x+1))^2)))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn affine_fractional_logarithmic_rate(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    checked_primitive_with(
        session,
        x,
        "exp(1/(1+log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))))*((exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))*((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))+(exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))+1)*(exp(x)/(1+exp(x))))*log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))^2+(exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))+log(1+exp(x))+2)*log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))*(2-log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))/(1+log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))))^2)*(1/(x+2)+((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))))",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn large_exponential_resonance(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "-exp(-129*x+1/(1+exp(x)))*exp(x)^130/(1+exp(x))^2",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn sparse_nested_risch_equation(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "exp(x^2+1/(1+exp(x)))*((exp(x)^129+1)*(2*x-exp(x)/(1+exp(x))^2)+129*exp(x)^129)",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn high_order_limited_risch_pole(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "exp(x)/((2+exp(x))*(1+exp(x))^13)-13*exp(x)*log(2+exp(x))/(1+exp(x))^14",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn high_order_risch_pole(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    checked_primitive_with(
        session,
        x,
        "((2+exp(x^2))-28*x*(x+1)*exp(x^2))/(2+exp(x^2))^15",
        IntegrateOptions {
            method: IntegrateMethod::Risch,
            ..Default::default()
        },
    )
}

fn high_degree_risch_residues(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "PositiveReals")?;
    let integrand = parse(ctx, "1/(1+log(x)^13)")?;
    let result = session.measure(|| {
        ctx.force(ctx.integrate(
            integrand,
            x,
            IntegrateOptions {
                method: IntegrateMethod::Risch,
                ..Default::default()
            },
        )?)
    })?;
    let parts = ctx.incomplete_parts(result, Default::default())?;
    if let [part] = parts.as_slice()
        && let [attempt] = part.attempts.as_slice()
        && attempt.method == "risch"
        && attempt.outcome == "not elementary"
        && attempt.reason.contains("normal-pole residue")
    {
        Ok("proved residue obstruction".to_owned())
    } else {
        Err(Error::new(
            ErrorKind::Internal,
            "missing normal-pole residue obstruction",
        ))
    }
}

fn primitive_shift_product(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "PositiveReals")?;
    let u = "log(x+1)";
    let s = format!("log(1+{u})");
    let a = format!("(1+{s}^2)");
    let t = format!("log(({u}+2)*{a})");
    let du = "1/(x+1)";
    let ds = format!("({du}/(1+{u}))");
    let dt = format!("({du}/({u}+2)+2*{s}*{ds}/{a})");
    checked_real_primitive(
        session,
        x,
        &format!("exp(1/{t}-{t}/2+{s}/3)*({ds}/{a}+{s}*({ds}/3-{du}/(2*({u}+2))-{dt}/{t}^2))",),
    )
}

fn elementary_coordinate<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let x = declared(session.ctx(), "x", "Reals")?;
    if I == 5 {
        for param in ["a", "b"] {
            declared(session.ctx(), param, "Reals")?;
        }
    }
    checked_real_primitive(
        session,
        x,
        [
            "x^2*(2+3*x^4)^(1/4)",
            "sqrt(3*x^2+7)/(x+1)^2",
            "1/((1-sin(x))*(2+cos(x)))",
            "1/(exp(x/2)+exp(x/3))",
            "artanh(tanh(2+x))^4",
            "x*artanh(tanh(a+b*x))^3",
        ][I],
    )
}

fn growing_exponential_ray(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "Reals")?;
    let input = parse(ctx, "exp(2*x-3)*x/(1+x^4)")?;
    let bounds = parse(ctx, "(0,∞)")?;
    let answer = session.measure(|| {
        ctx.force(ctx.integrate(
            input,
            x,
            IntegrateOptions {
                over: Some(Value::Expr(bounds)),
                ..Default::default()
            },
        )?)
    })?;
    if !ctx.is_complete(answer, Default::default())?
        || !text(ctx, answer)?.contains("improper_endpoint(∞, 0, ∞)")
    {
        return Err(Error::new(
            ErrorKind::Internal,
            "expected divergence at positive infinity",
        ));
    }
    Ok("diverges at positive infinity".into())
}

fn contour<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "Reals")?;
    let frequency = if matches!(I, 11 | 14 | 16) {
        Some(declared(ctx, "omega", "Reals")?)
    } else {
        None
    };
    let origin = if matches!(I, 15 | 28) {
        Some(declared(ctx, "a", "Reals")?)
    } else {
        None
    };
    let (input, bounds, expected) = [
        ("1/(1+x^4)^2", "(0,∞)", "3*pi*sqrt(2)/16"),
        ("cos(2*x)/(1+x^2)", "(-∞,∞)", "pi*exp(-2)"),
        ("log(x)^2/(1+x^2)", "(0,∞)", "pi^3/8"),
        ("log(2*(x-3))/(1+(x-3)^2)^2", "(3,∞)", "pi*(log(2)-1)/4"),
        ("log(x)/(x^2-1)", "(0,∞)", "pi^2/4"),
        ("log(abs(x^2-1))/(1+x^2)", "(-∞,∞)", "pi*log(2)"),
        ("log((x^2+4)/(x^2+9))/(x^2+1)", "(-∞,∞)", "2*pi*log(3/4)"),
        ("cos(x-pi/2)/x", "(0,∞)", "pi/2"),
        ("log(x^2)^2/(1+x^2)", "(0,∞)", "pi^3/2"),
        (
            "log((x^2-1)/(x^2+4))/(1+x^2)",
            "(-∞,∞)",
            "pi*log(2/9)+I*pi^2/2",
        ),
        ("cos(2*x+pi/3)/(1+x^2)", "(-∞,∞)", "pi*exp(-2)/2"),
        ("cos(omega*x)/(1+x^2)", "(0,∞)", "pi*exp(-2)/2"),
        ("cos(pi*x)/(x^2-1/4)", "(-∞,∞)", "-2*pi"),
        ("log(2*x^2)/(2*x^2-1)", "(0,∞)", "pi^2/(2*sqrt(2))"),
        ("x*sin(omega*x)/(1+x^2)", "(0,∞)", "-pi*exp(-2)/2"),
        ("1/(1+x^4)^2", "(a,∞)", "3*pi*sqrt(2)/16"),
        (
            "(1+x)*cos(omega*x+1)/(1+x^2)^2",
            "(-∞,∞)",
            "pi*exp(-2)*(3*cos(1)/2+sin(1))",
        ),
        ("log((x^2+1)/2)/(x^2-1)", "(-∞,∞)", "pi^2/2"),
        (
            "log((x^2+4)/(1+4*x^2))*(x^2+x-1)/(1+x^2)^2",
            "(0,∞)",
            "-pi/3",
        ),
        ("log(abs((x-1)/(x+1)))^2/(x^2+1)", "(-∞,∞)", "pi^3/4"),
        (
            "cos(x)*((1-x)/(1+x^2)-2*x*(x^2-3)/(1+x^2)^3)",
            "(0,∞)",
            "1+pi*exp(-1)/2",
        ),
        ("x*log((x^2+x+1)/(x^2-x+1))/(x^2+1)", "(0,∞)", "pi^2/6"),
        ("log(x/(x+1))^2/(x^2+(x+1)^2)", "(0,∞)", "pi^3/16"),
        (
            "(1-2*x-x^2)*log((x+2)/(x+3))/(1+x^2)^2",
            "(0,∞)",
            "6*log(3/2)/5-pi/10",
        ),
        (
            "(2*x^4+20*x^3+30*x^2-20*x-12)*log((x+2)/(x+3))^2/(1+x^2)^3",
            "(0,∞)",
            "(8*log(2)-9*log(3))/5+pi/10",
        ),
        (
            "(-x^6-4*x^4-11*x^2+4)*log((x^2+x+2)/(x^2-x+2))^2/(1+x^2)^4",
            "(-∞,∞)",
            "(9-7*sqrt(7)/2)*pi",
        ),
        ("sin(x)*(1/x+(1-8*x^2-x^4)/(1+x^2)^3)", "(0,∞)", "pi/2-1"),
        ("log(abs((x-1)/(x+1)))^2", "(-∞,∞)", "2*pi^2"),
        ("cos(2*x-2*a)/(1+(2*x-2*a)^2)", "(a,∞)", "pi*exp(-1)/4"),
        (
            "exp(-2*x)*cos(3*x)*(13/(1+x^2)+8*x/(1+x^2)^2+(6*x^2-2)/(1+x^2)^3)",
            "(0,∞)",
            "2",
        ),
    ][I];
    let f = parse(ctx, input)?;
    let over = Some(Value::Expr(parse(ctx, bounds)?));
    let answer = session.measure(|| {
        ctx.force(ctx.integrate(
            f,
            x,
            IntegrateOptions {
                over,
                ..Default::default()
            },
        )?)
    })?;
    let error = || {
        Error::new(
            ErrorKind::Internal,
            "contour integral did not agree with the reference",
        )
    };
    if !ctx.is_complete(answer, Default::default())? {
        return Err(error());
    }
    let answer = if let Some(omega) = frequency {
        ctx.substitute(answer, &[(omega, parse(ctx, "-2")?)], Default::default())?
    } else if let Some(a) = origin {
        ctx.substitute(answer, &[(a, parse(ctx, "0")?)], Default::default())?
    } else {
        answer
    };
    let reference = parse(ctx, expected)?;
    let parts = if I == 9 {
        ["real_part", "imaginary_part"]
            .into_iter()
            .map(|name| {
                let f = ctx.registry().function(name).ok_or_else(error)?;
                Ok::<_, Error>((
                    ctx.construct(f, &[answer])?,
                    ctx.construct(f, &[reference])?,
                ))
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        vec![(answer, reference)]
    };
    for (answer, reference) in parts {
        enclosed_reference(ctx, answer, reference)?;
    }
    Ok("complete, enclosed reference".into())
}

fn enclosed_reference(ctx: &Ctx<'_>, answer: Expr, reference: Expr) -> Result<(), Error> {
    let error = || {
        Error::new(
            ErrorKind::Internal,
            "value did not agree with the enclosed reference",
        )
    };
    let interval = |v| -> Result<(Expr, Expr), Error> {
        let numerical = ctx.force(ctx.numeric(
            v,
            NumericOptions {
                bits: Some(Integer::from_i64(30)),
                ..Default::default()
            },
        )?)?;
        let enclosure = ctx.force(ctx.enclosure(numerical, Default::default())?)?;
        let NodeView::Call {
            arguments: [lo, hi, _, _],
            ..
        } = ctx.view(enclosure)?
        else {
            return Err(error());
        };
        Ok((*lo, *hi))
    };
    let (lo, hi) = interval(answer)?;
    let (reference_lo, reference_hi) = interval(reference)?;
    for (a, b) in [(lo, reference_hi), (reference_lo, hi)] {
        let condition = ctx.construct_builtin(BuiltinFunction::LessOrEqual, &[a, b])?;
        if ctx.always(condition, Default::default())? != Truth::True {
            return Err(error());
        }
    }
    Ok(())
}

fn guarded_residue_primitive(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "Reals")?;
    let f = parse(
        ctx,
        "(exp(x)+1)/(exp(x)^3+3*x*exp(x)^2+(3*x^2+1)*exp(x)+x^3+x+1)",
    )?;
    let answer = session.measure(|| {
        ctx.force(ctx.integrate(
            f,
            x,
            IntegrateOptions {
                method: IntegrateMethod::Risch,
                ..Default::default()
            },
        )?)
    })?;
    if !ctx.is_complete(answer, Default::default())? {
        return Err(Error::new(
            ErrorKind::Internal,
            "expected an elementary local primitive",
        ));
    }
    let derivative = ctx.force(ctx.derivative(answer, x, Default::default())?)?;
    let at_zero = ctx.substitute(derivative, &[(x, parse(ctx, "0")?)], Default::default())?;
    enclosed_reference(ctx, at_zero, parse(ctx, "2/3")?)?;
    Ok("complete, checked derivative".into())
}

fn weighted_quadrature<const I: usize>(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "Reals")?;
    let (source, reference) = [
        ("sin(x)/(1+x)", "62144962423581335763926573/10^26"),
        ("exp(-x)/(1+x)", "59634736232319407434107850/10^26"),
        ("sin(x)/x", "157079632679489661923132169/10^26"),
    ][I];
    let pending = ctx.integrate(
        parse(ctx, source)?,
        x,
        IntegrateOptions {
            over: Some(Value::Expr(parse(ctx, "(0,∞)")?)),
            ..Default::default()
        },
    )?;
    let result = session.measure(|| {
        ctx.force(ctx.numeric(
            pending,
            NumericOptions {
                bits: Some(Integer::from_i64(16)),
                ..Default::default()
            },
        )?)
    })?;
    let interval = ctx.force(ctx.enclosure(result, Default::default())?)?;
    let member = ctx.element_of(parse(ctx, reference)?, interval, Default::default())?;
    if ctx.always(member, Default::default())? != Truth::True {
        return Err(Error::new(
            ErrorKind::Internal,
            "certified tail did not enclose the reference",
        ));
    }
    Ok("enclosed reference".into())
}

fn finite_affine_parts(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let x = declared(ctx, "x", "Reals")?;
    let a = declared(ctx, "a", "Reals")?;
    let f = parse(ctx, "(2+x)^2*exp(a*x)")?;
    let options = IntegrateOptions {
        over: Some(Value::Expr(parse(ctx, "(0,1)")?)),
        ..Default::default()
    };
    let answer = session.measure(|| ctx.force(ctx.integrate(f, x, options)?))?;
    if ctx.is_complete(answer, IsCompleteOptions::default())? {
        for (rate, expected) in [("0", "19/3"), ("1", "5*exp(1)-2")] {
            let at = ctx.substitute(answer, &[(a, parse(ctx, rate)?)], Default::default())?;
            let identity = ctx.equal_to(at, parse(ctx, expected)?, Default::default())?;
            if ctx.always(identity, Default::default())? != Truth::True {
                return Err(Error::new(
                    ErrorKind::Internal,
                    "incorrect affine-parts endpoint value",
                ));
            }
        }
        return Ok("complete in both rate cases".into());
    }
    Err(Error::new(
        ErrorKind::Internal,
        "affine-parts definite integral remained incomplete",
    ))
}

fn exponential_convolution(session: &Session<'_, '_>) -> Result<String, Error> {
    let ctx = session.ctx();
    let vars = ["t", "u", "k", "l", "u0"].map(|name| declared(ctx, name, "PositiveReals"));
    let [t, u, k, l, u0] = vars;
    let (t, u, k, l, u0) = (t?, u?, k?, l?, u0?);
    let f = parse(ctx, "k*u0*exp(l*u)*exp(-k*u)")?;
    let options = IntegrateOptions {
        over: Some(Value::Expr(parse(ctx, "(0,t)")?)),
        ..Default::default()
    };
    let result = session.measure(|| ctx.force(ctx.integrate(f, u, options)?))?;
    if !ctx.is_complete(result, IsCompleteOptions::default())? {
        return Err(Error::new(
            ErrorKind::Internal,
            "parameterized definite integral is incomplete",
        ));
    }
    // Check each rate regime against a definite value, including resonance.
    for (a, b, expected) in [(1, 1, "3"), (1, 2, "3*exp(1)-3"), (2, 1, "6-6*exp(-1)")] {
        let pair = |symbol, value| Ok::<_, Error>((symbol, ctx.integer(Integer::from_i64(value))?));
        let at = ctx.substitute(
            result,
            &[pair(t, 1)?, pair(k, a)?, pair(l, b)?, pair(u0, 3)?],
            Default::default(),
        )?;
        if ctx.force(ctx.expand(at, Default::default())?)? != parse(ctx, expected)? {
            return Err(Error::new(
                ErrorKind::Internal,
                "a rate specialization of the definite integral is incorrect",
            ));
        }
    }
    Ok("complete in all rate cases".into())
}

/// `benchmarks/integrate.py` and `benchmarks/manualintegrate.py`.
pub(crate) fn programs() -> Vec<(String, crate::session::Program)> {
    const RISCH: &str = "sympy-bench:benchmarks.integrate:";
    const MANUAL: &str = "sympy-bench:benchmarks.manualintegrate:";
    let mut programs: Vec<(String, crate::session::Program)> = vec![
        ("rubi:Bondarenko:9".into(), bondarenko_radical::<0>),
        ("rubi:Bondarenko:11".into(), bondarenko_radical::<1>),
        (
            "verin:integrate:hermite-checkpoint".into(),
            hermite_repeated_denominator,
        ),
        (
            "verin:integrate:finite-affine-parts".into(),
            finite_affine_parts,
        ),
        (
            format!("{RISCH}TimeIntegration01.time_doit[0]"),
            exponential_convolution,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateNestedRadical.time_nested_sqrt[0]"),
            nested_radical::<false>,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateNestedRadical.time_nested_sqrt_cubed[0]"),
            nested_radical::<true>,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateNestedRadical.time_polynomial_over_sqrt_linear[0]"),
            linear_radical::<false>,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateNestedRadical.time_sqrt_fractional_linear[0]"),
            linear_radical::<true>,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit[0]"),
            risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch02.time_doit_risch[0]"),
            risch_logarithm_of_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit[0]"),
            risch_powers_of_logarithm_one,
        ),
        (
            format!("{RISCH}TimeIntegrationRisch03.time_doit_risch[0]"),
            risch_powers_of_logarithm_one,
        ),
        (
            format!("{MANUAL}TimeManualIntegrateSymbolicQuadratic.time_rational_quadratic[0]"),
            rational_quadratic,
        ),
    ];
    for (name, program) in [
        (
            "sqrt_quadratic",
            symbolic_quadratic_radical::<0> as crate::session::Program,
        ),
        (
            "linear_over_sqrt_quadratic",
            symbolic_quadratic_radical::<1>,
        ),
        ("quadratic_power_reduction", symbolic_quadratic_radical::<2>),
    ] {
        programs.push((
            format!("{MANUAL}TimeManualIntegrateSymbolicQuadratic.time_{name}[0]"),
            program,
        ));
    }
    for (id, program) in [
        (
            "chebyshev-binomial",
            elementary_coordinate::<0> as crate::session::Program,
        ),
        ("euler-conic", elementary_coordinate::<1>),
        ("pole-aligned-trig", elementary_coordinate::<2>),
        ("commensurate-exponentials", elementary_coordinate::<3>),
        ("osr-inverse-wave", elementary_coordinate::<4>),
        ("osr-weighted-inverse-wave", elementary_coordinate::<5>),
        ("nested-risch-exponential", nested_tower::<0>),
        ("nested-risch-logarithm", nested_tower::<1>),
        ("bounded-risch-exponential", nested_tower::<2>),
        ("branching-risch-logarithm", nested_tower::<3>),
        ("decaying-over-nested-logarithm", nested_tower::<4>),
        ("fractional-logarithmic-rate", nested_tower::<5>),
        ("joint-limited-logarithmic-rates", nested_tower::<6>),
        ("shifted-logarithmic-rate", nested_tower::<7>),
        ("logarithmic-rate-with-exact-part", nested_tower::<8>),
        ("positive-dependent-logarithms", nested_tower::<9>),
        ("dependent-composed-exponentials", nested_tower::<10>),
        ("dependent-composed-logarithms", nested_tower::<11>),
        ("mixed-dependent-logarithms", nested_tower::<12>),
        ("fractional-rate-over-exponential-tower", nested_tower::<13>),
        (
            "dependent-exponential-logarithmic-factor",
            nested_tower::<14>,
        ),
        ("guarded-residue-primitive", guarded_residue_primitive),
        ("risch-primitive-infinity-gauge", nested_tower::<15>),
        ("risch-affine-coefficient-descent", nested_tower::<16>),
        ("risch-joint-fractional-gauge", nested_tower::<17>),
        ("risch-mixed-exponential-coordinates", nested_tower::<18>),
        ("risch-fractional-primitive-mode", nested_tower::<19>),
        ("risch-primitive-shift-product", primitive_shift_product),
        (
            "risch-parameter-absolute-logarithm",
            parameter_absolute_logarithm,
        ),
        (
            "risch-power-in-logarithmic-coordinate",
            power_in_logarithmic_coordinate,
        ),
        (
            "risch-power-with-polynomial-rate",
            power_with_polynomial_rate,
        ),
        (
            "risch-algebraic-constant-exponential",
            algebraic_constant_exponential::<false>,
        ),
        (
            "risch-algebraic-constant-rational-exponent",
            algebraic_constant_exponential::<true>,
        ),
        ("risch-high-order-normal-pole", high_order_risch_pole),
        (
            "risch-high-order-limited-pole",
            high_order_limited_risch_pole,
        ),
        (
            "risch-high-degree-residue-obstruction",
            high_degree_risch_residues,
        ),
        (
            "risch-sparse-rational-equation",
            sparse_rational_risch_equation,
        ),
        ("risch-sparse-nested-equation", sparse_nested_risch_equation),
        (
            "risch-large-exponential-resonance",
            large_exponential_resonance,
        ),
        ("risch-affine-exponential-modes", affine_exponential_modes),
        ("risch-affine-independent-tower", affine_independent_tower),
        ("risch-affine-growing-rate", affine_growing_rate),
        (
            "risch-affine-resonant-exponential",
            affine_resonant_exponential,
        ),
        (
            "risch-affine-decaying-primitive-rate",
            affine_decaying_primitive_rate,
        ),
        (
            "risch-affine-logarithmic-infinity",
            affine_logarithmic_infinity,
        ),
        (
            "risch-affine-fractional-logarithmic-rate",
            affine_fractional_logarithmic_rate,
        ),
        ("rational-keyhole", contour::<0>),
        ("fourier-semicircle", contour::<1>),
        ("logarithmic-keyhole", contour::<2>),
        ("translated-keyhole", contour::<3>),
        ("removable-keyhole-pole", contour::<4>),
        ("rational-logarithmic-weight", contour::<5>),
        ("complex-root-logarithmic-weight", contour::<6>),
        ("quarter-turn-fourier-contour", contour::<7>),
        ("monomial-logarithm-keyhole", contour::<8>),
        ("principal-logarithm-real-cuts", contour::<9>),
        ("nonrational-affine-fourier", contour::<10>),
        ("half-line-fourier-unsigned-frequency", contour::<11>),
        ("fourier-removable-cosine-poles", contour::<12>),
        ("keyhole-removable-algebraic-pole", contour::<13>),
        ("half-line-conditional-sine", contour::<14>),
        ("rational-keyhole-variable-origin", contour::<15>),
        ("fourier-ray-variable-origin", contour::<28>),
        ("damped-fourier-ray", contour::<29>),
        ("fourier-symbolic-frequency-and-phase", contour::<16>),
        ("rational-logarithm-removable-poles", contour::<17>),
        ("reciprocal-logarithmic-ray", contour::<18>),
        ("projective-logarithmic-keyhole", contour::<19>),
        ("projective-logarithmic-tail-decay", contour::<27>),
        ("fourier-ray-endpoint-and-residues", contour::<20>),
        ("logarithmic-decay-ray", contour::<21>),
        ("branch-endpoint-projective-keyhole", contour::<22>),
        ("rational-boundary-logarithmic-ray", contour::<23>),
        ("repeated-logarithmic-boundary-ray", contour::<24>),
        ("whole-line-logarithmic-boundary", contour::<25>),
        ("fourier-ray-removable-endpoint", contour::<26>),
        ("oscillatory-tail-quadrature", weighted_quadrature::<0>),
        ("damped-tail-quadrature", weighted_quadrature::<1>),
        ("growing-exponential-ray", growing_exponential_ray),
        ("removable-sine-tail-quadrature", weighted_quadrature::<2>),
    ] {
        programs.push((format!("verin:integrate:{id}"), program));
    }
    let polynomials: [crate::session::Program; 3] = [
        polynomial_degree_10,
        polynomial_degree_30,
        polynomial_degree_60,
    ];
    for (index, program) in polynomials.into_iter().enumerate() {
        programs.push((
            format!("{MANUAL}TimeManualIntegratePolynomial.time_manualintegrate[{index}]"),
            program,
        ));
    }
    programs
}
