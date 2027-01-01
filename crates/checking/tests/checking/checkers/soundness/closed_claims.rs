//! False claims for the checkers that read only closed problems, which the
//! symbolic traps of `hostile` cannot reach, and the checkers that never
//! prove anything. Each false claim is next to a true one, so that a
//! checker that refuses the whole problem is noticed.

use verin_api::AlgebraicNumbersOperations;
use verin_checking::{RecordedStep, check_certificate, record};
use verin_kernel::*;

use super::hostile::{build, integer, list, text, variable};
use super::{call, checked, not_proved, tuple};
use crate::support::*;

/// One problem, its true answer, and false ones.
struct Problem {
    operation: &'static str,
    inputs: Vec<Value>,
    answer: Value,
    wrong: Vec<Value>,
}

/// The operations whose checkers have closed problems here.
const CLOSED: &[&str] = &[
    "limit",
    "all_roots",
    "real_roots",
    "root_of",
    "minimal_polynomial",
    "to_root",
];

/// The operations whose checkers never prove a claim, not even a true one.
/// The symbolic traps say nothing of them.
const NEVER_PROVES: &[&str] = &["reduce", "is_in_ideal", "is_zero_dimensional"];

/// The polynomial in `x` with these coefficients, the constant one first.
fn polynomial(ctx: &Ctx<'_>, x: Expr, coefficients: &[i64]) -> Result<Expr, Error> {
    let mut sum = int(ctx, 0);
    for (degree, &coefficient) in coefficients.iter().enumerate() {
        if coefficient == 0 {
            continue;
        }
        let power = ctx.power(x, int(ctx, degree as i64))?;
        sum = ctx.add(sum, ctx.multiply(int(ctx, coefficient), power)?)?;
    }
    Ok(sum)
}

/// `value^(1/degree)`.
fn radical(ctx: &Ctx<'_>, value: i64, degree: i64) -> Result<Expr, Error> {
    ctx.power(int(ctx, value), fraction(ctx, 1, degree))
}

fn integers(ctx: &Ctx<'_>, values: &[i64]) -> Value {
    let values: Vec<Expr> = values.iter().map(|&value| int(ctx, value)).collect();
    list(&values)
}

fn limits(ctx: &Ctx<'_>) -> Result<Vec<Problem>, Error> {
    let t = variable(ctx);
    let reciprocal = ctx.power(t, int(ctx, -1))?;
    let infinity = ctx.construct_builtin(BuiltinFunction::Infinity, &[])?;
    let minus_infinity = ctx.construct_builtin(BuiltinFunction::NegativeInfinity, &[])?;
    let over = |top: Expr, bottom: Expr| ctx.multiply(top, ctx.power(bottom, int(ctx, -1))?);
    let limit = |expression: Expr, to: Expr, side: &str, answer: Expr, wrong: &[Expr]| Problem {
        operation: "limit",
        inputs: vec![
            Value::Expr(expression),
            Value::Expr(t),
            Value::Expr(to),
            text(side),
        ],
        answer: Value::Expr(answer),
        wrong: wrong.iter().map(|&value| Value::Expr(value)).collect(),
    };
    let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
    let sine = over(call(ctx, "sin", &[t]), t)?;
    let cosine = ctx.add(one, ctx.multiply(int(ctx, -1), call(ctx, "cos", &[t]))?)?;
    let second_order = over(cosine, ctx.power(t, two)?)?;
    // (2t + 1)/(t + 3)
    let rational = over(polynomial(ctx, t, &[1, 2])?, polynomial(ctx, t, &[3, 1])?)?;
    Ok(vec![
        // The value of the numerator, and of a quotient read as 0/0.
        limit(sine, zero, "both", one, &[zero, two, infinity]),
        // The first nonzero coefficient is not the one of t.
        limit(
            second_order,
            zero,
            "both",
            fraction(ctx, 1, 2),
            &[zero, one, infinity],
        ),
        // The sign on the other side of the pole.
        limit(reciprocal, zero, "left", minus_infinity, &[infinity, zero]),
        limit(reciprocal, zero, "right", infinity, &[minus_infinity, zero]),
        // The quotient of the constant coefficients, and the wrong degree.
        limit(
            rational,
            infinity,
            "both",
            two,
            &[fraction(ctx, 1, 3), zero, infinity],
        ),
    ])
}

fn roots(ctx: &Ctx<'_>) -> Result<Vec<Problem>, Error> {
    let t = variable(ctx);
    // (t - 1)^2 (t - 2) and t^2 - 2
    let repeated = polynomial(ctx, t, &[-2, 5, -4, 1])?;
    let quadratic = polynomial(ctx, t, &[-2, 0, 1])?;
    let root = radical(ctx, 2, 2)?;
    let negative = ctx.multiply(int(ctx, -1), root)?;
    let mut problems = Vec::new();
    for operation in ["all_roots", "real_roots"] {
        problems.push(Problem {
            operation,
            inputs: vec![Value::Expr(repeated), Value::Expr(t)],
            answer: integers(ctx, &[1, 1, 2]),
            wrong: vec![
                // A missing root, two wrong multiplicities, a wrong value,
                // and a wrong order.
                integers(ctx, &[1, 1]),
                integers(ctx, &[1, 2]),
                integers(ctx, &[1, 2, 2]),
                integers(ctx, &[1, 1, 3]),
                integers(ctx, &[2, 1, 1]),
                integers(ctx, &[]),
            ],
        });
        problems.push(Problem {
            operation,
            inputs: vec![Value::Expr(quadratic), Value::Expr(t)],
            answer: list(&[negative, root]),
            wrong: vec![
                list(&[root]),
                list(&[root, root]),
                list(&[root, negative]),
                list(&[negative, radical(ctx, 3, 2)?]),
            ],
        });
    }
    for (index, answer, neighbor) in [(0, negative, root), (1, root, negative)] {
        problems.push(Problem {
            operation: "root_of",
            inputs: vec![Value::Expr(quadratic), Value::Expr(t), integer(index)],
            answer: Value::Expr(answer),
            wrong: vec![Value::Expr(neighbor), Value::Expr(radical(ctx, 3, 2)?)],
        });
    }
    // (t - 1)(t^2 + 1)
    let mixed = Value::Expr(polynomial(ctx, t, &[-1, 1, -1, 1])?);
    let one = int(ctx, 1);
    let unit = radical(ctx, -1, 2)?;
    let conjugate = ctx.multiply(int(ctx, -1), unit)?;
    problems.push(Problem {
        operation: "all_roots",
        inputs: vec![mixed.clone(), Value::Expr(t)],
        answer: list(&[one, conjugate, unit]),
        wrong: vec![
            list(&[one, unit, conjugate]),
            list(&[conjugate, unit, one]),
            list(&[one, unit, unit]),
        ],
    });
    problems.push(Problem {
        operation: "real_roots",
        inputs: vec![mixed.clone(), Value::Expr(t)],
        answer: list(&[one]),
        wrong: vec![list(&[unit]), list(&[one, conjugate, unit])],
    });
    for (input, index, answer, wrong) in [
        (mixed.clone(), 0, one, conjugate),
        (mixed.clone(), 1, conjugate, unit),
        (mixed, 2, unit, conjugate),
        // The index counts the repeated root twice.
        (Value::Expr(repeated), 1, one, int(ctx, 2)),
        (Value::Expr(repeated), 2, int(ctx, 2), one),
    ] {
        problems.push(Problem {
            operation: "root_of",
            inputs: vec![input, Value::Expr(t), integer(index)],
            answer: Value::Expr(answer),
            wrong: vec![Value::Expr(wrong)],
        });
    }
    Ok(problems)
}

fn algebraic_values(ctx: &Ctx<'_>) -> Result<Vec<Problem>, Error> {
    let t = variable(ctx);
    let (square, cube) = (radical(ctx, 2, 2)?, radical(ctx, 2, 3)?);
    let in_t =
        |coefficients: &[i64]| Ok::<_, Error>(Value::Expr(polynomial(ctx, t, coefficients)?));
    // Root `index` of the polynomial with these coefficients.
    let node = |coefficients: &[i64], index: i64| {
        let body = polynomial(ctx, ctx.slot(0)?, coefficients)?;
        let arguments = [ctx.lambda(1, body)?, int(ctx, index)];
        Ok::<_, Error>(Value::Expr(build(ctx, "root", &arguments)?))
    };
    Ok(vec![
        Problem {
            operation: "minimal_polynomial",
            inputs: vec![Value::Expr(square), Value::Expr(t)],
            answer: in_t(&[-2, 0, 1])?,
            wrong: vec![
                // Reducible: (t^2 - 2)(t - 1) and (t^2 - 2)(t^2 + 2).
                in_t(&[2, -2, -1, 1])?,
                in_t(&[-4, 0, 0, 0, 1])?,
                // Irreducible, of another number.
                in_t(&[-3, 0, 1])?,
                in_t(&[-1, 1])?,
                // Not in the normal form.
                in_t(&[-4, 0, 2])?,
                in_t(&[2, 0, -1])?,
            ],
        },
        Problem {
            operation: "minimal_polynomial",
            inputs: vec![Value::Expr(int(ctx, 2)), Value::Expr(t)],
            answer: in_t(&[-2, 1])?,
            wrong: vec![in_t(&[-4, 0, 1])?, in_t(&[2, 1])?],
        },
        Problem {
            operation: "to_root",
            inputs: vec![Value::Expr(square)],
            answer: node(&[-2, 0, 1], 1)?,
            wrong: vec![
                node(&[-2, 0, 1], 0)?,
                node(&[-3, 0, 1], 1)?,
                Value::Expr(ctx.multiply(int(ctx, -1), square)?),
            ],
        },
        Problem {
            operation: "to_root",
            inputs: vec![Value::Expr(cube)],
            // The real root comes before the conjugate pair.
            answer: node(&[-2, 0, 0, 1], 0)?,
            wrong: vec![node(&[-2, 0, 0, 1], 1)?, node(&[-2, 0, 0, 1], 2)?],
        },
    ])
}

/// The true answers are read, and the false ones are not proved. With
/// `decides`, the checker confirms every true answer here, at least
/// numerically, and refutes every false one.
fn check_problems(problems: fn(&Ctx<'_>) -> Result<Vec<Problem>, Error>, decides: bool) {
    check_chosen(problems, decides, None);
}

/// The same for the problems at some positions of the list only.
fn check_chosen(
    problems: fn(&Ctx<'_>) -> Result<Vec<Problem>, Error>,
    decides: bool,
    positions: Option<&[usize]>,
) {
    with_ctx(|ctx| {
        for (position, problem) in problems(ctx)?.into_iter().enumerate() {
            if positions.is_some_and(|some| !some.contains(&position)) {
                continue;
            }
            let operation = problem.operation;
            assert!(!problem.wrong.is_empty());
            let level = checked(ctx, operation, &problem.inputs, problem.answer.clone())?;
            assert!(
                !matches!(level, EvidenceLevel::Unsupported | EvidenceLevel::Failed),
                "{operation} does not read {:?}: {level:?}",
                problem.inputs
            );
            if decides {
                assert!(
                    matches!(
                        level,
                        EvidenceLevel::VerinProved | EvidenceLevel::NumericallyChecked
                    ),
                    "{operation} leaves {:?} open: {level:?}",
                    problem.inputs
                );
            }
            for wrong in problem.wrong {
                assert_ne!(wrong, problem.answer, "{operation} has a true trap");
                let level = checked(ctx, operation, &problem.inputs, wrong.clone());
                if decides {
                    assert!(
                        matches!(&level, Err(error)
                            if matches!(error.kind, ErrorKind::ClaimRefuted { .. })),
                        "{operation} does not refute {wrong:?}: {level:?}"
                    );
                }
                assert!(not_proved(level), "{operation} proves the false {wrong:?}");
            }
        }
        Ok(())
    });
}

#[test]
fn no_false_closed_limit_is_proved() {
    check_problems(limits, false);
}

#[test]
fn a_false_list_of_repeated_roots_is_refuted() {
    check_chosen(roots, true, Some(&[0]));
}

#[test]
fn a_false_list_of_repeated_real_roots_is_refuted() {
    check_chosen(roots, true, Some(&[2]));
}

/// Of `t² - 2`.
#[test]
fn a_false_radical_root_is_refuted() {
    check_chosen(roots, true, Some(&[1, 3, 4]));
}

/// `(t - 1)(t² + 1)` has one real root, and its repeated roots count twice.
#[test]
fn a_false_rational_root_is_refuted() {
    check_chosen(roots, true, Some(&[7, 11, 12]));
}

#[test]
fn a_complex_root_for_a_real_one_is_refuted() {
    check_chosen(roots, true, Some(&[8]));
}

#[test]
#[ignore = "slow: isolates complex roots for every claim"]
fn every_false_root_is_refuted() {
    check_problems(roots, true);
}

#[test]
fn no_false_minimal_polynomial_is_proved() {
    check_chosen(algebraic_values, false, Some(&[0, 1]));
}

/// The cube root of 2 as one of its conjugates.
#[test]
fn no_false_root_of_a_value_is_proved() {
    check_chosen(algebraic_values, false, Some(&[3]));
}

#[test]
#[ignore = "slow: compares isolated roots for every claim"]
fn no_false_algebraic_value_is_proved() {
    check_problems(algebraic_values, false);
}

/// The checker of the root operations confirms a list only numerically.
/// The certificate is what proves one, so it must see the same faults.
fn no_certificate_proves(wrong: &[&[i64]]) {
    with_ctx(|ctx| {
        let t = variable(ctx);
        let p = polynomial(ctx, t, &[-2, 5, -4, 1])?;
        let kind = ctx.registry().certificate_kind("root_isolation");
        let (roots, recording) = record(ctx, |ctx| ctx.all_roots(p, t, Default::default()));
        roots?;
        let honest = recording
            .steps()
            .into_iter()
            .find_map(|step| match step {
                RecordedStep::Operation(step) => step.certificate.filter(|c| Some(c.kind) == kind),
                RecordedStep::Construction(_) => None,
            })
            .expect("a certificate of the roots");
        let with_values = |values: &[i64]| {
            let values: Vec<Expr> = values.iter().map(|&value| int(ctx, value)).collect();
            let mut certificate = honest.clone();
            certificate.payload[2] = tuple(ctx, &values);
            certificate.claim = ctx.claim_call(BuiltinFunction::Tuple, &certificate.payload)?;
            check_certificate(ctx, &certificate)
        };
        assert_eq!(with_values(&[1, 1, 2])?, EvidenceLevel::VerinProved);
        for &wrong in wrong {
            assert!(not_proved(with_values(wrong)), "{wrong:?} is proved");
        }
        Ok(())
    });
}

#[test]
fn no_certificate_proves_a_wrong_number_of_roots() {
    no_certificate_proves(&[&[1, 1], &[1, 2]]);
}

#[test]
fn no_certificate_proves_a_wrong_multiplicity() {
    no_certificate_proves(&[&[1, 2, 2]]);
}

#[test]
fn no_certificate_proves_a_wrong_value_or_order() {
    no_certificate_proves(&[&[1, 1, 3], &[2, 1, 1]]);
}

/// When one of these checkers learns to prove, this test fails: then take
/// the operation off [`NEVER_PROVES`] and give it false closed claims.
#[test]
fn some_checkers_never_prove_even_a_true_claim() {
    with_ctx(|ctx| {
        let t = variable(ctx);
        let square = Value::Expr(polynomial(ctx, t, &[-1, 0, 1])?);
        let divisor = list(&[polynomial(ctx, t, &[-1, 1])?]);
        for &operation in NEVER_PROVES {
            // By t - 1, t^2 - 1 leaves 0 and is in the ideal.
            let (inputs, answer) = match operation {
                "reduce" => (
                    vec![
                        square.clone(),
                        divisor.clone(),
                        list(&[t]),
                        text("lexicographic"),
                        Value::Nothing,
                    ],
                    Value::Expr(int(ctx, 0)),
                ),
                "is_in_ideal" => (
                    vec![square.clone(), divisor.clone(), list(&[t]), Value::Nothing],
                    Value::Bool(true),
                ),
                "is_zero_dimensional" => (
                    vec![divisor.clone(), list(&[t]), Value::Nothing],
                    Value::Bool(true),
                ),
                other => panic!("{other} has no true claim here"),
            };
            assert_eq!(
                checked(ctx, operation, &inputs, answer)?,
                EvidenceLevel::Inconclusive,
                "{operation} no longer leaves every claim open"
            );
        }
        Ok(())
    });
}

/// Both lists name operations of the table of hostile claims, once, and
/// every closed one has a problem.
#[test]
fn the_closed_and_unproved_operations_are_checked() {
    with_ctx(|ctx| {
        let mut closed: Vec<&str> = Vec::new();
        for problems in [limits(ctx)?, roots(ctx)?, algebraic_values(ctx)?] {
            closed.extend(problems.iter().map(|problem| problem.operation));
        }
        closed.sort_unstable();
        closed.dedup();
        let mut listed = CLOSED.to_vec();
        listed.sort_unstable();
        assert_eq!(closed, listed);
        for operation in CLOSED.iter().chain(NEVER_PROVES) {
            assert!(
                verin_checking::checked_operations().any(|name| name == *operation),
                "{operation} has no checker"
            );
        }
        assert!(!CLOSED.iter().any(|name| NEVER_PROVES.contains(name)));
        Ok(())
    });
}
