use crate::engine::*;
use crate::support::*;
use cedar_checking::{RecordedStep, check_certificate, record};

fn certified(
    ctx: &Ctx<'_>,
    e: Expr,
    root: bool,
    expected: EvidenceLevel,
) -> Result<(Expr, Certificate), Error> {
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
        assert!(cedar_format::theorems::is_known_theorem(&cite.0))
    }
    assert_eq!(
        check_certificate(ctx, &cert)?,
        expected,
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
            let linear = matches!(s, "0" | "-2/3");
            let eq_level = if linear
                || matches!(
                    s,
                    "sqrt(2)+sqrt(3)"
                        | "1/(1+sqrt(2))"
                        | "sqrt(2+sqrt(2))"
                        | "sqrt(2)*sqrt(3)+sqrt(6)"
                ) {
                EvidenceLevel::CedarProved
            } else {
                EvidenceLevel::Inconclusive
            };
            // The cyclotomic case needs cofactor exclusion; reading the
            // indexed cubic needs isolation beyond the real tower path.
            let mp_level = if matches!(s, "(-1)^(2/7)" | "root((#1 ↦ #1^3-#1-1), 0)+1") {
                EvidenceLevel::Inconclusive
            } else {
                EvidenceLevel::CedarProved
            };
            let (mp, _) = certified(ctx, e, false, mp_level)?;
            assert_eq!(mp, parse(ctx, p), "{s}: {}", text(ctx, mp));
            let (r, _) = certified(ctx, e, true, eq_level)?;
            let root_mp_level = if matches!(
                s,
                "(-1)^(2/7)" | "(1+I)^(1/2)" | "root((#1 ↦ #1^3-#1-1), 0)+1"
            ) {
                EvidenceLevel::Inconclusive
            } else {
                EvidenceLevel::CedarProved
            };
            assert_eq!(certified(ctx, r, false, root_mp_level)?.0, mp);
        }
        // The cubic needs modular irreducibility, not just a checked
        // annihilating relation or one of the closed-form degree checks.
        let (mp, _) = certified(
            ctx,
            parse(ctx, "2^(1/3)"),
            false,
            EvidenceLevel::CedarProved,
        )?;
        assert_eq!(mp, parse(ctx, "x^3-2"));
        Ok(())
    });
}

#[test]
#[ignore = "slow: randomized degree, substitution and factor checks"]
fn independent_square_classes() {
    with_ctx(|ctx| {
        let x = parse(ctx, "x");
        let mut seed = 0x743f_u32;
        let mut draw = |n| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            (seed >> 8) % n
        };
        let primes = [2, 3, 5, 7, 11, 13];
        for _ in 0..32 {
            let i = draw(6u32) as usize;
            let j = (i + 1 + draw(5) as usize) % 6;
            let (p, q) = (primes[i], primes[j]);
            let (a, b, c) = (1 + draw(8), 1 + draw(8), draw(17) as i32 - 8);
            let e = parse(ctx, &format!("{a}*sqrt({p})-{b}*sqrt({q})+({c})"));
            let (mp, _) = certified(ctx, e, false, EvidenceLevel::CedarProved)?;
            // The two independent sign changes give four distinct conjugates.
            assert_eq!(
                ctx.degree(mp, &[x], DegreeOptions::default())?,
                Integer::from_i64(4)
            );
            assert_eq!(ctx.factor(mp, FactorOptions::default())?, mp);
            let at = ctx.substitute(mp, &[(x, e)], SubstituteOptions::default())?;
            assert_eq!(ctx.expand(at, ExpandOptions::default())?, parse(ctx, "0"));
            let (r, _) = certified(ctx, e, true, EvidenceLevel::CedarProved)?;
            // Two distinct roots of the same quartic, opposite sign changes.
            let negative = ctx.multiply(parse(ctx, "-1"), r)?;
            let shifted = ctx.add(negative, parse(ctx, &(2 * c).to_string()))?;
            assert_eq!(
                certified(ctx, shifted, false, EvidenceLevel::CedarProved)?.0,
                mp
            );
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: adversarial algebraic witnesses"]
fn rejects_wrong_conjugate_and_fake_irreducibility() {
    with_ctx(|ctx| {
        let e = parse(ctx, "sqrt(2)");
        let (_, mut cert) = certified(ctx, e, true, EvidenceLevel::CedarProved)?;
        cert.payload[2] = parse(ctx, "-sqrt(2)");
        cert.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &cert.payload)?;
        assert_eq!(check_certificate(ctx, &cert)?, EvidenceLevel::Failed);
        let (_, mut cert) = certified(ctx, e, false, EvidenceLevel::CedarProved)?;
        // A genuine annihilator, with a single reducible modular factor.
        let fake = parse(ctx, "(#1 ↦ #1^4-5*#1^2+6)");
        cert.payload[2] = parse(ctx, "x^4-5*x^2+6");
        cert.payload[3] = fake;
        cert.payload[4] = fake;
        cert.payload[5] = parse(ctx, "5");
        cert.payload.truncate(6);
        cert.payload.push(fake);
        cert.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &cert.payload)?;
        assert_eq!(check_certificate(ctx, &cert)?, EvidenceLevel::Failed);

        // The same reducible annihilator now has a valid separable split
        // modulo 23 and valid lifts modulo 529. No single lift divides it
        // over Q; the replay must reach nonadjacent pairs of lifts.
        cert.payload[5] = parse(ctx, "23");
        cert.payload.truncate(6);
        for lift in [
            "(#1 ↦ #1+156)",
            "(#1 ↦ #1+223)",
            "(#1 ↦ #1-156)",
            "(#1 ↦ #1-223)",
        ] {
            cert.payload.push(parse(ctx, lift));
        }
        cert.claim = ctx.construct_builtin(BuiltinFunction::Tuple, &cert.payload)?;
        assert_eq!(check_certificate(ctx, &cert)?, EvidenceLevel::Failed);
        Ok(())
    });
}

#[test]
fn rational_minimal_polynomial_is_primitive() {
    with_ctx(|ctx| {
        let e = parse(ctx, "-3/5");
        let (mp, _) = certified(ctx, e, false, EvidenceLevel::CedarProved)?;
        assert_eq!(mp, parse(ctx, "5*x+3"));
        assert!(
            ctx.minimal_polynomial(e, e, MinimalPolynomialOptions::default())
                .is_err()
        );
        assert!(
            ctx.to_root(parse(ctx, "x+1"), ToRootOptions::default())
                .is_err()
        );
        Ok(())
    });
}
