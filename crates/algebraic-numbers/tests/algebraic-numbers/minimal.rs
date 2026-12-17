use crate::support::*;
use cedar::*;
use cedar_checking::{RecordedStep, check_certificate, record};

fn certified(ctx: &Ctx<'_>, e: Expr, root: bool) -> Result<(Expr, Certificate), Error> {
    let x = parse(ctx, "x");
    let (res, rec) = record(ctx, |ctx| {
        if root {
            ctx.to_root(e, ToRootOptions::default())
        } else {
            ctx.minimal_polynomial(e, x, MinimalPolynomialOptions::default())
        }
    });
    let value = res?;
    let cert = rec
        .steps()
        .into_iter()
        .rev()
        .find_map(|s| match s {
            RecordedStep::Operation(op) => op.certificate,
            _ => None,
        })
        .unwrap();
    for cite in &cert.cites {
        assert!(cedar_checking::theorems::is_known_theorem(&cite.0))
    }
    assert_eq!(
        check_certificate(ctx, &cert)?,
        EvidenceLevel::CedarProved,
        "{} -> {}",
        text(ctx, e),
        text(ctx, value)
    );
    Ok((value, cert))
}

#[test]
#[ignore = "slow: exact algebraic certificates"]
fn algebraic_examples() {
    with_ctx(|ctx| {
        for (s, p) in [
            ("0", "x"),
            ("-2/3", "3*x+2"),
            ("I", "x^2+1"),
            ("sqrt(2)+sqrt(3)", "x^4-10*x^2+1"),
            ("sqrt(2+sqrt(2))", "x^4-4*x^2+2"),
            ("1/(1+sqrt(2))", "x^2+2*x-1"),
            ("(-1)^(2/7)", "x^6+x^5+x^4+x^3+x^2+x+1"),
            ("(1+I)^(1/2)", "x^4-2*x^2+2"),
            ("sqrt(2)*sqrt(3)+sqrt(6)", "x^2-24"),
            ("root((#1 ↦ #1^3-#1-1), 0)+1", "x^3-3*x^2+2*x-1"),
        ] {
            let e = parse(ctx, s);
            let (mp, _) = certified(ctx, e, false)?;
            assert_eq!(mp, parse(ctx, p), "{s}: {}", text(ctx, mp));
            let (r, _) = certified(ctx, e, true)?;
            assert_eq!(certified(ctx, r, false)?.0, mp);
        }
        Ok(())
    });
}
