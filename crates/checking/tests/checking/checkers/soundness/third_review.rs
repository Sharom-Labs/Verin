//! Must-fail tests from the third review of the exact checkers (R1-R6 in
//! `docs/design/checker-extraction.md`): each false claim must not be
//! `CedarProved` or `LeanCertified`.

use cedar_checking::check_claim;
use cedar_kernel::*;

use super::{add, certificate, checked, not_proved, power, times, tuple};
use crate::support::*;

fn refuted(result: &Result<EvidenceLevel, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted { .. },
            ..
        })
    )
}

fn root_two(ctx: &Ctx<'_>) -> Expr {
    ctx.power(int(ctx, 2), fraction(ctx, 1, 2)).unwrap()
}

/// `c = (1 + √2)^2 - 3 - 2√2`: zero, kept unexpanded. With `√2` an
/// opaque atom `t` it reads as `t^2 - 2`, a nonzero polynomial.
fn radical_zero(ctx: &Ctx<'_>) -> Expr {
    let r = root_two(ctx);
    let c = add(
        ctx,
        &[
            power(ctx, add(ctx, &[int(ctx, 1), r]), 2),
            int(ctx, -3),
            times(ctx, int(ctx, -2), r),
        ],
    );
    assert_ne!(c, int(ctx, 0));
    c
}

fn exprs(items: &[Expr]) -> Vec<Value> {
    items.iter().map(|&e| Value::Expr(e)).collect()
}

#[test]
fn r1_a_radical_zero_leading_coefficient_does_not_fix_the_degree() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = radical_zero(ctx);
        // x + c*x^5 has degree 1.
        let e = add(ctx, &[x, times(ctx, c, power(ctx, x, 5))]);
        let degree = |claimed: i64| {
            checked(
                ctx,
                "degree",
                &[Value::Expr(e), Value::List(vec![Value::Expr(x)])],
                Value::Integer(Integer::from_i64(claimed)),
            )
        };
        assert!(not_proved(degree(5)));
        assert!(!refuted(&degree(1)));
        let payload = |claimed: i64| {
            let payload = vec![e, tuple(ctx, &[x]), int(ctx, claimed)];
            certificate(ctx, "degree", tuple(ctx, &payload), payload)
        };
        assert!(not_proved(payload(5)));
        assert!(!refuted(&payload(1)));
        Ok(())
    });
}

#[test]
fn r1_a_radical_zero_leading_coefficient_does_not_fix_a_pseudo_remainder() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = radical_zero(ctx);
        // prem(x^2, c*x^2 + x) = prem(x^2, x) = 0, not -x.
        let a = power(ctx, x, 2);
        let b = add(ctx, &[times(ctx, c, a), x]);
        let minus_x = times(ctx, int(ctx, -1), x);
        assert!(not_proved(checked(
            ctx,
            "pseudo_remainder",
            &exprs(&[a, b, x]),
            Value::Expr(minus_x)
        )));
        // With the quotient 1: c*x^2 = 1*(c*x^2 + x) - x.
        let payload = vec![a, b, x, minus_x, int(ctx, 1)];
        assert!(not_proved(certificate(
            ctx,
            "pseudo_division",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r1_a_radical_zero_leading_coefficient_does_not_fix_a_resultant() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = radical_zero(ctx);
        // res(c*x + 1, x) = res(1, x) = 1, not det [[c, 1], [1, 0]] = -1.
        let a = add(ctx, &[times(ctx, c, x), int(ctx, 1)]);
        let minus_one = int(ctx, -1);
        assert!(not_proved(checked(
            ctx,
            "resultant",
            &exprs(&[a, x, x]),
            Value::Expr(minus_one)
        )));
        let payload = vec![a, x, x, minus_one];
        assert!(not_proved(certificate(
            ctx,
            "resultant",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r1_a_radical_zero_leading_coefficient_does_not_fix_a_discriminant() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = radical_zero(ctx);
        // c*x^3 + 2x^2 + 1 = 2x^2 + 1 has discriminant -8; the formal cubic
        // one is -32 - 27c^2 = -32.
        let f = add(
            ctx,
            &[
                times(ctx, c, power(ctx, x, 3)),
                times(ctx, int(ctx, 2), power(ctx, x, 2)),
                int(ctx, 1),
            ],
        );
        let formal = add(
            ctx,
            &[int(ctx, -32), times(ctx, int(ctx, -27), power(ctx, c, 2))],
        );
        assert!(not_proved(checked(
            ctx,
            "discriminant",
            &exprs(&[f, x]),
            Value::Expr(formal)
        )));
        let payload = vec![f, x, formal];
        assert!(not_proved(certificate(
            ctx,
            "discriminant",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r1_a_radical_zero_leading_coefficient_does_not_fix_subresultants() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let c = radical_zero(ctx);
        // f = c*x^2 + x = x and g = x + 1: S_0 = res(x, x + 1) = 1, not the
        // formal det [[c, 1, 0], [1, 1, 0], [0, 1, 1]] = c - 1 = -1.
        let f = add(ctx, &[times(ctx, c, power(ctx, x, 2)), x]);
        let g = add(ctx, &[x, int(ctx, 1)]);
        let last = add(ctx, &[c, int(ctx, -1)]);
        assert!(not_proved(checked(
            ctx,
            "subresultants",
            &exprs(&[f, g, x]),
            Value::List(exprs(&[f, g, last]))
        )));
        let payload = vec![f, g, x, f, g, last];
        assert!(not_proved(certificate(
            ctx,
            "subresultant_sequence",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r2_a_gcd_must_be_normalized() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let gcd = |a: Expr, b: Expr, g: Expr| checked(ctx, "gcd", &exprs(&[a, b]), Value::Expr(g));
        assert!(not_proved(gcd(int(ctx, 6), int(ctx, 4), int(ctx, 5))));
        assert!(not_proved(gcd(int(ctx, 2), int(ctx, 3), int(ctx, 1000))));
        assert!(not_proved(gcd(x, x, times(ctx, int(ctx, -7), x))));
        assert!(not_proved(gcd(x, x, times(ctx, int(ctx, -1), x))));
        let payload = vec![
            int(ctx, 6),
            int(ctx, 4),
            int(ctx, 5),
            fraction(ctx, 6, 5),
            fraction(ctx, 4, 5),
        ];
        assert!(not_proved(certificate(
            ctx,
            "gcd_cofactors",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r3_a_factorization_must_have_irreducible_factors() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let x2_minus_1 = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        let x2_plus_1 = add(ctx, &[power(ctx, x, 2), int(ctx, 1)]);
        let x4_minus_1 = add(ctx, &[power(ctx, x, 4), int(ctx, -1)]);
        let product = times(ctx, x2_minus_1, x2_plus_1);
        let factor = |input: Expr, result: Expr| {
            checked(ctx, "factor", &[Value::Expr(input)], Value::Expr(result))
        };
        assert!(not_proved(factor(x4_minus_1, product)));
        assert!(not_proved(factor(x2_minus_1, x2_minus_1)));
        // Nonmonic and with a positive nonsquare discriminant.
        let nonmonic = add(
            ctx,
            &[times(ctx, int(ctx, 2), power(ctx, x, 2)), x, int(ctx, -1)],
        );
        let positive = add(
            ctx,
            &[times(ctx, int(ctx, 2), power(ctx, x, 2)), x, int(ctx, -2)],
        );
        assert!(not_proved(factor(nonmonic, nonmonic)));
        assert_eq!(factor(positive, positive)?, EvidenceLevel::CedarProved);
        let payload = vec![x4_minus_1, product];
        assert!(not_proved(certificate(
            ctx,
            "factorization",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

/// The same candidate is presented as an unsplit factor in each public route.
fn check_scaled_quartic(b: i64, expect_proof: bool) {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let f = add(
            ctx,
            &[
                times(ctx, int(ctx, 16), power(ctx, x, 4)),
                times(ctx, int(ctx, b), power(ctx, x, 2)),
                int(ctx, 1),
            ],
        );
        let payload = vec![f, f];
        for verdict in [
            checked(ctx, "factor", &[Value::Expr(f)], Value::Expr(f)),
            certificate(ctx, "factorization", tuple(ctx, &payload), payload),
        ] {
            if expect_proof {
                assert_eq!(verdict?, EvidenceLevel::CedarProved);
            } else {
                assert!(not_proved(verdict));
            }
        }
        Ok(())
    });
}

#[test]
fn scaled_lifts_prove_nonmonic_factorizations() {
    // Substitute 2*x into x^4 - 10*x^2 + 1. Its Galois group is the
    // Klein four group, so no good prime gives an irreducible image.
    check_scaled_quartic(-40, true);
}

#[test]
fn scaled_lifts_cannot_prove_an_unsplit_product() {
    // The two rational quadratics 4*x^2 ± 6*x + 1 multiply to this polynomial.
    check_scaled_quartic(-28, false);
}

#[test]
fn shifted_even_quartics_require_irreducibility_evidence() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let quartic = |b, a| {
            add(
                ctx,
                &[
                    power(ctx, x, 4),
                    times(ctx, int(ctx, 4), power(ctx, x, 3)),
                    times(ctx, int(ctx, b), power(ctx, x, 2)),
                    times(ctx, int(ctx, a), x),
                    int(ctx, -1),
                ],
            )
        };
        let verdict = |p| checked(ctx, "factor", &[Value::Expr(p)], Value::Expr(p));
        // With y = x + 1, these are y⁴ - 4y² + 2 and y⁴ - 3y² + 1.
        assert_eq!(verdict(quartic(2, -4))?, EvidenceLevel::CedarProved);
        assert!(not_proved(verdict(quartic(3, -2))));
        Ok(())
    });
}

#[test]
fn r3_a_cancelled_fraction_must_be_in_lowest_terms() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let numerator = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        let denominator = add(ctx, &[x, int(ctx, -1)]);
        let fraction = times(ctx, numerator, ctx.power(denominator, int(ctx, -1))?);
        assert!(not_proved(checked(
            ctx,
            "cancel",
            &[Value::Expr(fraction)],
            Value::Expr(fraction)
        )));
        Ok(())
    });
}

#[test]
fn r5_a_rational_groebner_basis_is_primitive_over_the_integers() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        // <2x - 1> answered by x - 1/2 (= 1/2 * (2x - 1)).
        let input = add(ctx, &[times(ctx, int(ctx, 2), x), int(ctx, -1)]);
        let monic = add(ctx, &[x, fraction(ctx, -1, 2)]);
        let cofactors = tuple(ctx, &[tuple(ctx, &[fraction(ctx, 1, 2)])]);
        let payload = vec![
            tuple(ctx, &[input]),
            tuple(ctx, &[x]),
            int(ctx, 0),
            int(ctx, 0),
            tuple(ctx, &[monic]),
            cofactors,
        ];
        assert!(not_proved(certificate(
            ctx,
            "groebner_basis",
            tuple(ctx, &payload),
            payload
        )));
        Ok(())
    });
}

#[test]
fn r6_a_reflexive_equation_of_an_undefined_side() {
    with_ctx(|ctx| {
        let c = radical_zero(ctx);
        let Ok(undefined) = ctx.power(c, int(ctx, -1)) else {
            return Ok(());
        };
        let claim = ctx.construct_builtin(BuiltinFunction::Equal, &[undefined, undefined])?;
        assert!(not_proved(check_claim(ctx, claim)));
        Ok(())
    });
}

/// The engine's own answers, checked by the operation's checker.
fn engine_level(ctx: &Ctx<'_>, name: &str, inputs: &[Value]) -> Result<EvidenceLevel, Error> {
    let output = ctx.call_named(name, inputs)?;
    let output = match output {
        Value::Expr(e) => Value::Expr(ctx.force(e)?),
        other => other,
    };
    checked(ctx, name, inputs, output)
}

#[test]
fn r2_the_engines_normalized_gcds_stay_proved() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let i = ctx.power(int(ctx, -1), fraction(ctx, 1, 2))?;
        let pairs = [
            (
                times(ctx, fraction(ctx, 1, 2), x),
                times(ctx, fraction(ctx, 1, 3), x),
            ),
            (times(ctx, int(ctx, -2), x), times(ctx, int(ctx, -4), x)),
            (
                times(ctx, fraction(ctx, 1, 2), x),
                times(ctx, times(ctx, i, fraction(ctx, 1, 3)), x),
            ),
            (int(ctx, 6), int(ctx, 4)),
            (
                add(ctx, &[power(ctx, x, 2), int(ctx, 1)]),
                add(ctx, &[x, times(ctx, int(ctx, -1), i)]),
            ),
            (
                add(
                    ctx,
                    &[power(ctx, x, 2), times(ctx, int(ctx, -1), power(ctx, y, 2))],
                ),
                add(
                    ctx,
                    &[times(ctx, int(ctx, 3), y), times(ctx, int(ctx, -3), x)],
                ),
            ),
        ];
        for (a, b) in pairs {
            assert_eq!(
                engine_level(ctx, "gcd", &exprs(&[a, b]))?,
                EvidenceLevel::CedarProved
            );
        }
        Ok(())
    });
}

#[test]
fn r3_the_engines_factorizations_stay_proved() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let x4_minus_1 = add(ctx, &[power(ctx, x, 4), int(ctx, -1)]);
        let xy = add(ctx, &[times(ctx, x, y), times(ctx, int(ctx, 2), x)]);
        for e in [x4_minus_1, xy] {
            assert_eq!(
                engine_level(ctx, "factor", &[Value::Expr(e)])?,
                EvidenceLevel::CedarProved
            );
        }
        Ok(())
    });
}

#[test]
fn r3_the_engines_cancellations_stay_proved() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let x2_minus_y2 = add(
            ctx,
            &[power(ctx, x, 2), times(ctx, int(ctx, -1), power(ctx, y, 2))],
        );
        let x_minus_y = add(ctx, &[x, times(ctx, int(ctx, -1), y)]);
        let quotient = times(ctx, x2_minus_y2, ctx.power(x_minus_y, int(ctx, -1))?);
        assert_eq!(
            engine_level(ctx, "cancel", &[Value::Expr(quotient)])?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn r3_coprime_does_not_require_a_global_bezout_identity() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let f = times(ctx, x, ctx.power(y, int(ctx, -1))?);
        assert_eq!(
            checked(ctx, "cancel", &[Value::Expr(f)], Value::Expr(f))?,
            EvidenceLevel::CedarProved
        );
        Ok(())
    });
}

#[test]
fn r3_squarefree_factors_must_show_multiplicity() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let base = add(ctx, &[times(ctx, x, y), int(ctx, 1)]);
        let expanded = add(
            ctx,
            &[
                times(ctx, power(ctx, x, 2), power(ctx, y, 2)),
                times(ctx, int(ctx, 2), times(ctx, x, y)),
                int(ctx, 1),
            ],
        );
        let square = power(ctx, base, 2);
        let check = |result| checked(ctx, "factor", &[Value::Expr(expanded)], Value::Expr(result));
        assert!(not_proved(check(expanded)));
        assert_eq!(check(square)?, EvidenceLevel::CedarProved);
        Ok(())
    });
}
