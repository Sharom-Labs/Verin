use crate::support::*;
use cedar::*;
use cedar_checking::{RecordedStep, check_certificate, record};

fn certified(inputs: &[&str]) {
    for &s in inputs {
        with_plain_ctx(|ctx| {
            let e = parse(ctx, s);
            let f = integrate_with(ctx, e, "x", "risch")?;
            assert!(
                ctx.is_complete(f, IsCompleteOptions::default())?,
                "{s}: {}",
                text(ctx, f)
            );
            assert_eq!(f, integrate_with(ctx, e, "x", "auto")?, "{s}");
            Ok(())
        });
        assert_eq!(
            evidence(&[], s),
            EvidenceLevel::CedarProved,
            "{s}: {}",
            integral(s)
        );
    }
}
#[test]
#[ignore = "slow: differential tower reductions and certificate replay"]
fn tower() {
    certified(&[
        "exp(x)",
        "x*exp(x)",
        "2*x*exp(x^2)",
        "log(x)/x",
        "log(x^2+1)",
        "log(x)^3",
        "1/(x*log(x))",
        "exp(x)/(1+exp(x))",
        "1/(1+exp(x))",
        "exp(x)/(1+exp(x))^2",
        "(x-1)*exp(x)/x^2",
        "exp(x)^(-2)",
        "(1+exp(x))/(x+exp(x))",
        "1/(x*log(x)^2)",
        "(1-exp(x))/(x+exp(x))^2 + 2*exp(x)/(x+exp(x))^2",
    ]);
}
#[test]
#[ignore = "slow: independent negative certificate replay, including tampering"]
fn obstruction_is_not_a_search_failure() {
    for (s, negative) in [
        ("exp(-x^2)", true),
        ("x^2*exp(x^2)", true),
        ("exp(x)/x", true),
        ("exp((x+1)^2)", true),
        ("log(x)/(1+x)", true),
        ("1/(x+exp(x))", true),
        ("1/log(x)", true),
        ("exp(sin(x^2))", false),
        ("exp(sin(x))", false),
    ] {
        with_plain_ctx(|ctx| {
            let e = parse(ctx, s);
            let (res, rec) = record(ctx, |ctx| integrate_with(ctx, e, "x", "risch"));
            assert!(!ctx.is_complete(res?, IsCompleteOptions::default())?, "{s}");
            let mut seen = false;
            for step in rec.steps() {
                if let RecordedStep::Operation(op) = step
                    && let Some(mut cert) = op.certificate
                    && Some(cert.kind) == ctx.registry().certificate_kind("not_elementary")
                {
                    assert_eq!(
                        check_certificate(ctx, &cert)?,
                        EvidenceLevel::CedarProved,
                        "{s}"
                    );
                    seen = true;
                    cert.payload[0] = parse(ctx, "2*x*exp(x^2)");
                    cert.claim =
                        ctx.construct_builtin(BuiltinFunction::Tuple, &cert.payload[..2])?;
                    assert_eq!(check_certificate(ctx, &cert)?, EvidenceLevel::Failed, "{s}");
                }
            }
            assert_eq!(seen, negative, "{s}");
            Ok(())
        });
    }
}
#[test]
#[ignore = "slow: polynomial and cyclic Risch equations"]
fn modes() {
    certified(&[
        "sin(x)",
        "cos(x)",
        "x*cos(3*x)",
        "x^3*exp(x/4)*cos(x)",
        "sinh(x)",
        "x*cosh(2*x)",
        "exp(x)*cos(exp(x))",
        "x^10*exp(x)",
        "log(x)^4+log(x)^2+1",
    ]);
}
#[test]
#[ignore = "slow: Laurent powers"]
fn waves() {
    certified(&[
        "sin(x)^7*cos(x)^4",
        "tan(x)^7*sec(x)^4",
        "cot(x)^9*csc(x)^3",
        "sin(x)^5*cos(x)^6",
        "(cot(x)^2+1)^3*csc(x)^2*cot(x)^3",
        "(sec(x)^2+tan(x)*sec(x))^2/(sec(x)+tan(x))^2",
        "tan(x)",
        "tanh(x)",
        "sin(x)^2",
        "1/cosh(x)",
        "exp(10*x)*sin(exp(x))",
    ]);
}
#[test]
#[ignore = "slow: pullbacks"]
fn nested() {
    certified(&[
        "exp(sqrt(2)*x)",
        "exp(exp(x))*exp(x)",
        "log(log(x))/(x*log(x))",
        "x^3*exp(-x^4)*(1+x^4)^2",
        "exp(cos(x^2))*sin(x^2)*x*(1+cos(x^2))",
        "exp(2*x)/(1+exp(x))",
        "x*sin(x^2)",
        "cos(log(x))/x",
        "exp(x/(x+1))/(x+1)^2",
    ]);
}

#[test]
#[ignore = "slow: parameter specialization and independent jets"]
fn singular_frequency() {
    for (s, at_zero) in [
        ("exp(a*x)", "x"),
        ("x*sin(a*x)", "0"),
        ("x^2*cos(a*x)", "x^3/3"),
    ] {
        with_plain_ctx(|ctx| {
            let f = integrate_with(ctx, parse(ctx, s), "x", "risch")?;
            let answer = ctx.substitute(
                f,
                &[(parse(ctx, "a"), parse(ctx, "0"))],
                SubstituteOptions::default(),
            )?;
            assert_eq!(answer, parse(ctx, at_zero), "{s}: {}", text(ctx, answer));
            Ok(())
        });
        assert_eq!(evidence(&[], s), EvidenceLevel::NumericallyChecked, "{s}");
    }
}
