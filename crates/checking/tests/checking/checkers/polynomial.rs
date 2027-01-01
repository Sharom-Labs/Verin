//! The algebra checkers for polynomials in a main variable (pseudo
//! remainders, resultants, discriminants, subresultants), degrees, and
//! gcds over the Gaussian rationals, on hand-computed results.

use verin_api::{AlgebraOperations, ResultantOptions};
use verin_checking::check_certificate;
use verin_kernel::*;

use super::is_refuted;
use crate::support::*;

/// A polynomial written as terms joined by `+`, each a product of `*`
/// factors: integers, symbols, `I`, and `name^k`. `"x^2+-4*c"`.
fn polynomial(ctx: &Ctx<'_>, text: &str) -> Expr {
    let mut sum = int(ctx, 0);
    for term in text.split('+') {
        let mut product = int(ctx, 1);
        for factor in term.split('*') {
            let (base, exponent) = factor.split_once('^').unwrap_or((factor, "1"));
            let base = if let Some(name) = base.strip_prefix('-') {
                product = ctx.multiply(product, int(ctx, -1)).unwrap();
                name
            } else {
                base
            };
            let value = match base {
                "" => int(ctx, 1),
                "I" => ctx.power(int(ctx, -1), fraction(ctx, 1, 2)).unwrap(),
                _ => match base.parse::<i64>() {
                    Ok(n) => int(ctx, n),
                    Err(_) => symbol(ctx, base),
                },
            };
            let power = ctx
                .power(value, int(ctx, exponent.parse().unwrap()))
                .unwrap();
            product = ctx.multiply(product, power).unwrap();
        }
        sum = ctx.add(sum, product).unwrap();
    }
    sum
}

fn expressions(ctx: &Ctx<'_>, texts: &[&str]) -> Vec<Value> {
    texts
        .iter()
        .map(|text| Value::Expr(polynomial(ctx, text)))
        .collect()
}

fn checked(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let checker = ctx.registry().checkers(ctx.operation(operation).unwrap())[0];
    checker(ctx, inputs, output)
}

/// `operation(inputs) = output`, all written as polynomials.
fn level(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[&str],
    output: &str,
) -> Result<EvidenceLevel, Error> {
    let output = Value::Expr(polynomial(ctx, output));
    checked(ctx, operation, &expressions(ctx, inputs), &output)
}

fn refuted_at_a_point<T: std::fmt::Debug>(result: Result<T, Error>) -> bool {
    matches!(
        result,
        Err(Error {
            kind: ErrorKind::ClaimRefuted {
                counterexample: Some(_),
                ..
            },
            ..
        })
    )
}

fn certificate(ctx: &Ctx<'_>, kind: &str, payload: &[&str]) -> Result<EvidenceLevel, Error> {
    let payload: Vec<Expr> = payload.iter().map(|text| polynomial(ctx, text)).collect();
    let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
    check_certificate(
        ctx,
        &Certificate {
            kind: ctx.registry().certificate_kind(kind).unwrap(),
            claim,
            payload,
            cites: Vec::new(),
        },
    )
}

#[test]
fn symbolic_resultants_are_proved_and_a_wrong_sign_refuted() {
    with_ctx(|ctx| {
        // res(x^2 + y, x - 1) = (1 + y), x - 1 being monic and linear.
        let inputs = ["x^2+y", "x+-1", "x"];
        assert_eq!(
            level(ctx, "resultant", &inputs, "y+1")?,
            EvidenceLevel::VerinProved
        );
        assert!(refuted_at_a_point(level(
            ctx,
            "resultant",
            &inputs,
            "-y+-1"
        )));
        assert_eq!(
            level(ctx, "resultant", &["x^2+y", "0", "x"], "0")?,
            EvidenceLevel::VerinProved
        );
        let payload = ["x^2+y", "x+-1", "x", "y+1"];
        assert_eq!(
            certificate(ctx, "resultant", &payload)?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

fn is_not_proved_without_a_logarithm(operations: &[&str]) {
    with_ctx(|ctx| {
        // disc(x + log(y)) = 1 only where log(y) is defined, so not at 0.
        let (x, y, one) = (symbol(ctx, "x"), symbol(ctx, "y"), int(ctx, 1));
        let log = ctx.construct_builtin(BuiltinFunction::Log, &[y])?;
        let a = ctx.add(x, log)?;
        let b = ctx.add(a, one)?;
        let [a, b, x, one] = [a, b, x, one].map(Value::Expr);
        for (operation, inputs) in [
            ("discriminant", vec![a.clone(), x.clone()]),
            ("resultant", vec![a.clone(), b.clone(), x.clone()]),
            ("pseudo_remainder", vec![b, a, x]),
        ] {
            if !operations.contains(&operation) {
                continue;
            }
            let found = checked(ctx, operation, &inputs, &one)?;
            assert_ne!(found, EvidenceLevel::VerinProved, "{operation}");
        }
        Ok(())
    });
}

#[test]
fn a_discriminant_that_lost_a_logarithm_is_not_proved() {
    is_not_proved_without_a_logarithm(&["discriminant"]);
}

#[test]
fn a_resultant_that_lost_a_logarithm_is_not_proved() {
    is_not_proved_without_a_logarithm(&["resultant"]);
}

#[test]
fn a_pseudo_remainder_that_lost_a_logarithm_is_not_proved() {
    is_not_proved_without_a_logarithm(&["pseudo_remainder"]);
}

#[test]
fn symbolic_resultant_survives_a_swap_after_a_nonunit_pivot() {
    with_ctx(|ctx| {
        // The third pivot is zero before swapping. The previous pivot is
        // nonconstant, with an imaginary coefficient in the input ring.
        // At the roots of f, the second polynomial has value x.
        let f = "I*a*x^2+1";
        for (g, expected) in [("I*a*x^2+x+1", "I*a"), (f, "0")] {
            assert_eq!(
                level(ctx, "resultant", &[f, g, "x"], expected)?,
                EvidenceLevel::VerinProved,
            );
        }
        Ok(())
    });
}

#[test]
fn gaussian_resultants_from_the_engine_check_in_both_orders() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let f = polynomial(ctx, "x^3+I*x+2");
        // Swapping polynomials of odd degrees reverses the sign. Both
        // engine answers must survive the independent determinant check.
        let g = polynomial(ctx, "x+1+I");
        for (a, b) in [(f, g), (g, f)] {
            let r = ctx.resultant(a, b, x, ResultantOptions::default())?;
            let inputs = [Value::Expr(a), Value::Expr(b), Value::Expr(x)];
            assert_eq!(
                checked(ctx, "resultant", &inputs, &Value::Expr(r))?,
                EvidenceLevel::VerinProved,
            );
        }
        Ok(())
    });
}

#[test]
fn discriminants_are_proved_over_symbolic_and_gaussian_coefficients() {
    with_ctx(|ctx| {
        let inputs = ["x^2+b*x+c", "x"];
        assert_eq!(
            level(ctx, "discriminant", &inputs, "b^2+-4*c")?,
            EvidenceLevel::VerinProved
        );
        assert!(refuted_at_a_point(level(
            ctx,
            "discriminant",
            &inputs,
            "-1*b^2+4*c"
        )));
        assert_eq!(
            level(ctx, "discriminant", &["2*x^2+3*x+4", "x"], "-23")?,
            EvidenceLevel::VerinProved
        );
        // a x^3 + d: -27 a^2 d^2.
        assert_eq!(
            level(ctx, "discriminant", &["a*x^3+d", "x"], "-27*a^2*d^2")?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn pseudo_remainders_are_proved_and_wrong_ones_refuted() {
    with_ctx(|ctx| {
        // 4 (x^2 + 1) = (2x - 1)(2x + 1) + 5.
        let inputs = ["x^2+1", "2*x+1", "x"];
        assert_eq!(
            level(ctx, "pseudo_remainder", &inputs, "5")?,
            EvidenceLevel::VerinProved
        );
        assert!(refuted_at_a_point(level(
            ctx,
            "pseudo_remainder",
            &inputs,
            "4"
        )));
        for payload in [
            ["x^2+1", "2*x+1", "x", "5", "2*x+-1"],
            // I²(x² + 1) = (Ix − 1)(Ix + 1): both the scale and
            // multiply-back use the imaginary coordinate.
            ["x^2+1", "I*x+1", "x", "0", "I*x+-1"],
        ] {
            assert_eq!(
                certificate(ctx, "pseudo_division", &payload)?,
                EvidenceLevel::VerinProved
            );
        }
        let wrong_quotient = ["x^2+1", "2*x+1", "x", "5", "2*x+1"];
        assert!(is_refuted(certificate(
            ctx,
            "pseudo_division",
            &wrong_quotient
        )));
        // When deg(a) < deg(b), the quotient is zero, not arbitrary.
        let short = ["x+1", "x^2+1", "x", "x+1", "0"];
        assert_eq!(
            certificate(ctx, "pseudo_division", &short)?,
            EvidenceLevel::VerinProved
        );
        let wrong_short = ["x+1", "x^2+1", "x", "x+1", "1"];
        assert!(is_refuted(certificate(
            ctx,
            "pseudo_division",
            &wrong_short
        )));
        Ok(())
    });
}

#[test]
fn subresultant_sequences_check_every_member_and_termination() {
    with_ctx(|ctx| {
        let inputs = expressions(ctx, &["x^2", "x+y", "x"]);
        let sequence = |items: &[&str]| Value::List(expressions(ctx, items));
        // S_0(x^2, x + y) = y^2.
        let right = sequence(&["x^2", "x+y", "y^2"]);
        assert_eq!(
            checked(ctx, "subresultants", &inputs, &right)?,
            EvidenceLevel::VerinProved
        );
        let negated = sequence(&["x^2", "x+y", "-1*y^2"]);
        assert!(refuted_at_a_point(checked(
            ctx,
            "subresultants",
            &inputs,
            &negated
        )));
        // Stopping early: S_0 does not vanish.
        let short = sequence(&["x^2", "x+y"]);
        assert!(refuted_at_a_point(checked(
            ctx,
            "subresultants",
            &inputs,
            &short
        )));
        // The larger degree comes first.
        let swapped = sequence(&["x+y", "x^2", "y^2"]);
        assert!(is_refuted(checked(ctx, "subresultants", &inputs, &swapped)));
        // S_1(x^3 + 1, x^2 + 1) = 1 - x and S_0 = 2.
        let inputs = expressions(ctx, &["x^3+1", "x^2+1", "x"]);
        let right = sequence(&["x^3+1", "x^2+1", "1+-1*x", "2"]);
        assert_eq!(
            checked(ctx, "subresultants", &inputs, &right)?,
            EvidenceLevel::VerinProved
        );
        let wrong = sequence(&["x^3+1", "x^2+1", "1+x", "2"]);
        assert!(refuted_at_a_point(checked(
            ctx,
            "subresultants",
            &inputs,
            &wrong
        )));

        Ok(())
    });
}

#[test]
fn symbolic_subresultants_include_every_coefficient_of_the_last_column() {
    with_ctx(|ctx| {
        // S_1(x^3 + y, x^2 + 1) = y - x and S_0 = y^2 + 1.
        let inputs = expressions(ctx, &["x^3+y", "x^2+1", "x"]);
        let sequence = |s1| Value::List(expressions(ctx, &["x^3+y", "x^2+1", s1, "y^2+1"]));
        assert_eq!(
            checked(ctx, "subresultants", &inputs, &sequence("y+-1*x"))?,
            EvidenceLevel::VerinProved
        );
        assert!(refuted_at_a_point(checked(
            ctx,
            "subresultants",
            &inputs,
            &sequence("y+x")
        )));
        Ok(())
    });
}

#[test]
fn degrees_are_proved_and_wrong_ones_refuted() {
    with_ctx(|ctx| {
        let inputs = [
            Value::Expr(polynomial(ctx, "x^2*y+y^3*z")),
            Value::List(expressions(ctx, &["x", "y", "w"])),
        ];
        let three = Value::Integer(Integer::from_i64(3));
        assert_eq!(
            checked(ctx, "degree", &inputs, &three)?,
            EvidenceLevel::VerinProved
        );
        let four = Value::Integer(Integer::from_i64(4));
        assert!(is_refuted(checked(ctx, "degree", &inputs, &four)));
        Ok(())
    });
}

#[test]
fn gaussian_expansion_is_proved_with_the_original_pole() {
    with_ctx(|ctx| {
        // (x + i)^2 / (x - 1) = (x^2 + 2ix - 1) / (x - 1), off x = 1.
        let left = ctx.power(polynomial(ctx, "x+I"), int(ctx, 2))?;
        let right = polynomial(ctx, "x^2+2*I*x+-1");
        let reciprocal = ctx.power(polynomial(ctx, "x+-1"), int(ctx, -1))?;
        let payload = vec![
            ctx.multiply(left, reciprocal)?,
            ctx.multiply(right, reciprocal)?,
        ];
        let claim = ctx.construct_builtin(BuiltinFunction::Tuple, &payload)?;
        assert_eq!(
            check_certificate(
                ctx,
                &Certificate {
                    kind: ctx.registry().certificate_kind("expansion").unwrap(),
                    claim,
                    payload,
                    cites: Vec::new(),
                },
            )?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn gaussian_gcds_are_proved_and_wrong_ones_refuted() {
    with_ctx(|ctx| {
        let inputs = ["x^2+1", "x+-1*I"];
        assert_eq!(
            level(ctx, "gcd", &inputs, "x+-1*I")?,
            EvidenceLevel::VerinProved
        );
        assert!(is_refuted(level(ctx, "gcd", &inputs, "x+I")));
        let payload = ["x^2+1", "x+-1*I", "x+-1*I", "x+I", "1"];
        assert_eq!(
            certificate(ctx, "gcd_cofactors", &payload)?,
            EvidenceLevel::VerinProved
        );
        // (x^2 + 1) - x*x = 1 is a Bézout witness; changing the sign
        // must invalidate the certificate even though multiply-back holds.
        let bezout = ["x^2+1", "x", "1", "x^2+1", "x", "1", "-x"];
        assert_eq!(
            certificate(ctx, "gcd_cofactors", &bezout)?,
            EvidenceLevel::VerinProved
        );
        let wrong = ["x^2+1", "x", "1", "x^2+1", "x", "1", "x"];
        assert!(is_refuted(certificate(ctx, "gcd_cofactors", &wrong)));
        Ok(())
    });
}

#[test]
#[ignore = "slow: an 18 by 18 Sylvester determinant at eight points"]
fn large_resultants_are_checked_at_points() {
    with_ctx(|ctx| {
        // x^9 + y is monic, so res(x^9 + y, x^9 + 2) = res(x^9 + y, 2 - y).
        let inputs = ["x^9+y", "x^9+2", "x"];
        let expected = ctx.power(polynomial(ctx, "2+-1*y"), int(ctx, 9))?;
        let output = Value::Expr(expected);
        let inputs = expressions(ctx, &inputs);
        assert_eq!(
            checked(ctx, "resultant", &inputs, &output)?,
            EvidenceLevel::NumericallyChecked
        );
        let negated = Value::Expr(ctx.multiply(int(ctx, -1), expected)?);
        assert!(refuted_at_a_point(checked(
            ctx,
            "resultant",
            &inputs,
            &negated
        )));
        Ok(())
    });
}

#[test]
fn related_atoms_are_checked_at_points() {
    with_ctx(|ctx| {
        // With s = y^(1/2), res(x - s, x^2 - y) = s^2 - y = 0, which the
        // independent-atom reading cannot see.
        let y = symbol(ctx, "y");
        let root = ctx.power(y, fraction(ctx, 1, 2))?;
        let x = symbol(ctx, "x");
        let a = ctx.add(x, ctx.multiply(int(ctx, -1), root)?)?;
        let inputs = [
            Value::Expr(a),
            Value::Expr(polynomial(ctx, "x^2+-1*y")),
            Value::Expr(x),
        ];
        let level = checked(ctx, "resultant", &inputs, &Value::Expr(int(ctx, 0)))?;
        assert_eq!(level, EvidenceLevel::NumericallyChecked);
        Ok(())
    });
}

#[test]
fn an_unshared_guard_must_preserve_the_cancelled_pole() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let input = polynomial(ctx, "x^2+-1");
        let over = ctx.power(polynomial(ctx, "x+-1"), int(ctx, -1))?;
        let fraction = ctx.multiply(input, over)?;
        let sum = polynomial(ctx, "x+1");
        let off = relation(ctx, BuiltinFunction::NotEqual, x, int(ctx, 1));
        let guarded = assume(ctx, sum, off)?;
        let inputs = [Value::Expr(fraction)];
        assert_eq!(
            checked(ctx, "expand", &inputs, &Value::Expr(guarded))?,
            EvidenceLevel::VerinProved
        );
        assert!(!matches!(
            checked(ctx, "expand", &inputs, &Value::Expr(sum)),
            Ok(EvidenceLevel::VerinProved)
        ));
        Ok(())
    });
}

#[test]
fn heap_exponent_vectors_preserve_distinct_atom_indices() {
    with_ctx(|ctx| {
        let a = polynomial(ctx, "a+b+c+d+e+f+g+h");
        let x = symbol(ctx, "x");
        let product = ctx.multiply(a, x)?;
        let expanded = polynomial(ctx, "a*x+b*x+c*x+d*x+e*x+f*x+g*x+h*x");
        assert_eq!(
            checked(
                ctx,
                "expand",
                &[Value::Expr(product)],
                &Value::Expr(expanded)
            )?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}

#[test]
fn shared_variables_do_not_require_the_cofactors_to_generate_one() {
    with_ctx(|ctx| {
        // x+y and x-y vanish together at the origin, but have no common factor.
        let inputs = ["x^2+x*y", "x^2+-1*x*y"];
        assert_eq!(level(ctx, "gcd", &inputs, "x")?, EvidenceLevel::VerinProved);
        Ok(())
    });
}

#[test]
fn algebraic_coefficient_gcds_are_not_refuted_by_the_cartesian_checker() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let two = int(ctx, 2);
        let radical = ctx.power(two, fraction(ctx, 1, 2))?;
        let left = ctx.add(ctx.power(x, two)?, int(ctx, -2))?;
        let right = ctx.add(x, ctx.multiply(int(ctx, -1), radical)?)?;
        assert_eq!(
            checked(
                ctx,
                "gcd",
                &[Value::Expr(left), Value::Expr(right)],
                &Value::Expr(right)
            )?,
            EvidenceLevel::Inconclusive
        );
        Ok(())
    });
}

#[test]
fn a_gcd_with_an_independent_symbolic_root_can_be_proved() {
    with_ctx(|ctx| {
        let a = symbol(ctx, "a");
        let x = symbol(ctx, "x");
        let radical = ctx.power(a, fraction(ctx, 1, 2))?;
        let g = ctx.multiply(radical, x)?;
        let multiple = ctx.multiply(radical, ctx.power(x, int(ctx, 2))?)?;
        assert_eq!(
            checked(
                ctx,
                "gcd",
                &[Value::Expr(g), Value::Expr(multiple)],
                &Value::Expr(g)
            )?,
            EvidenceLevel::VerinProved
        );
        Ok(())
    });
}
