//! Must-fail tests for the soundness bugs in
//! `docs/design/checker-extraction.md` (B1-B14): each false claim must not
//! be `VerinProved` or `LeanCertified`. Refusing or refuting it is fine.

mod atoms;
mod certificate_kinds;
mod closed_claims;
mod generator_domains;
mod hostile;
mod interval_domains;
mod matrix_powers;
mod repeated_roots;
mod sampled_domains;
mod series_parameters;
mod subspaces;
mod third_review;

use verin_checking::{check_certificate, check_claim};
use verin_kernel::*;

use crate::support::*;

/// Whether `result` does not claim a proof: any level below
/// `VerinProved`, or an error (refuted, unsupported input).
fn not_proved(result: Result<EvidenceLevel, Error>) -> bool {
    !matches!(
        result,
        Ok(EvidenceLevel::VerinProved | EvidenceLevel::LeanCertified)
    )
}

fn checked(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: Value,
) -> Result<EvidenceLevel, Error> {
    let checker = ctx.registry().checkers(ctx.operation(operation).unwrap())[0];
    checker(ctx, inputs, &output)
}

fn call(ctx: &Ctx<'_>, name: &str, arguments: &[Expr]) -> Expr {
    ctx.construct(ctx.registry().function(name).unwrap(), arguments)
        .unwrap()
}

fn add(ctx: &Ctx<'_>, terms: &[Expr]) -> Expr {
    terms
        .iter()
        .fold(int(ctx, 0), |sum, &t| ctx.add(sum, t).unwrap())
}

fn times(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Expr {
    ctx.multiply(a, b).unwrap()
}

fn power(ctx: &Ctx<'_>, a: Expr, n: i64) -> Expr {
    ctx.power(a, int(ctx, n)).unwrap()
}

/// `(x + c)^2 - x^2 - 2c x - c^2`: zero, but left unexpanded.
fn hidden_zero(ctx: &Ctx<'_>, x: Expr, c: i64) -> Expr {
    let shifted = power(ctx, add(ctx, &[x, int(ctx, c)]), 2);
    add(
        ctx,
        &[
            shifted,
            times(ctx, int(ctx, -1), power(ctx, x, 2)),
            times(ctx, int(ctx, -2 * c), x),
            int(ctx, -c * c),
        ],
    )
}

fn tuple(ctx: &Ctx<'_>, items: &[Expr]) -> Expr {
    ctx.construct_builtin(BuiltinFunction::Tuple, items)
        .unwrap()
}

fn certificate(
    ctx: &Ctx<'_>,
    kind: &str,
    claim: Expr,
    payload: Vec<Expr>,
) -> Result<EvidenceLevel, Error> {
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

/// A function symbol declared in `Functions(codomain, 1)`.
fn function(ctx: &Ctx<'_>, name: &str, codomain: &str) -> Expr {
    let codomain = call(ctx, codomain, &[]);
    let space = call(ctx, "Functions", &[codomain, int(ctx, 1)]);
    let options = SymbolOptions {
        domain: Some(space),
        ..SymbolOptions::default()
    };
    ctx.symbol(name, options).unwrap()
}

#[test]
fn b1_a_reciprocal_of_an_unexpanded_zero_is_not_a_proof() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let d = hidden_zero(ctx, x, 1);
        let e = hidden_zero(ctx, x, 2);
        // x = x*E/D: the right side is undefined everywhere.
        let right = times(ctx, x, times(ctx, e, ctx.power(d, int(ctx, -1))?));
        let payload = vec![x, right];
        let claim = tuple(ctx, &payload);
        assert!(not_proved(certificate(ctx, "expansion", claim, payload)));
        assert!(not_proved(checked(
            ctx,
            "simplify",
            &[Value::Expr(x)],
            Value::Expr(right)
        )));
        Ok(())
    });
}

#[test]
fn b1_a_guard_with_an_unexpanded_zero_difference_is_not_dropped() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let d = hidden_zero(ctx, x, 1);
        let guard = relation(ctx, BuiltinFunction::NotEqual, d, int(ctx, 0));
        let Ok(guarded) = assume(ctx, x, guard) else {
            return Ok(());
        };
        assert!(not_proved(checked(
            ctx,
            "simplify",
            &[Value::Expr(x)],
            Value::Expr(guarded)
        )));
        Ok(())
    });
}

#[test]
fn b2_a_guard_only_atom_keeps_its_domain() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let log = call(ctx, "log", &[y]);
        let reciprocal = ctx.power(x, int(ctx, -1))?;
        // x*(log(y) + 1) - x*log(y) != 0 reads as x != 0.
        let difference = add(
            ctx,
            &[
                times(ctx, x, add(ctx, &[log, int(ctx, 1)])),
                times(ctx, int(ctx, -1), times(ctx, x, log)),
            ],
        );
        let guard = relation(ctx, BuiltinFunction::NotEqual, difference, int(ctx, 0));
        let Ok(guarded) = assume(ctx, reciprocal, guard) else {
            return Ok(());
        };
        assert!(not_proved(checked(
            ctx,
            "simplify",
            &[Value::Expr(reciprocal)],
            Value::Expr(guarded)
        )));
        Ok(())
    });
}

#[test]
fn b3_declared_function_values_are_not_closed() {
    with_ctx(|ctx| {
        let f = function(ctx, "f", "Integers");
        let at_zero = ctx.apply(f, &[int(ctx, 0)])?;
        let at_one = ctx.apply(f, &[int(ctx, 1)])?;
        let claim = relation(ctx, BuiltinFunction::Equal, at_zero, at_one);
        assert!(not_proved(check_claim(ctx, claim)));
        let difference = add(ctx, &[at_zero, times(ctx, int(ctx, -1), at_one)]);
        assert!(not_proved(checked(
            ctx,
            "simplify",
            &[Value::Expr(difference)],
            Value::Expr(int(ctx, 0))
        )));
        Ok(())
    });
}

/// `g(4x) - 4g(3x) + 6g(2x) - 4g(x) + g(0)`: zero for every cubic `g`.
fn fourth_difference(ctx: &Ctx<'_>, g: Expr, x: Expr) -> Expr {
    let mut terms = Vec::new();
    for (k, c) in [(4, 1), (3, -4), (2, 6), (1, -4), (0, 1)] {
        let at = ctx.apply(g, &[times(ctx, int(ctx, k), x)]).unwrap();
        terms.push(times(ctx, int(ctx, c), at));
    }
    add(ctx, &terms)
}

#[test]
fn b3_declared_functions_do_not_decide_limits() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let g = function(ctx, "g", "Reals");
        let n = fourth_difference(ctx, g, x);
        let x4 = power(ctx, x, 4);
        let expression = times(ctx, add(ctx, &[n, x4]), ctx.power(x4, int(ctx, -1))?);
        // For g(t) = t^4 the limit is 25, not 1.
        let inputs = [
            Value::Expr(expression),
            Value::Expr(x),
            Value::Expr(int(ctx, 0)),
            Value::Text("both".into()),
        ];
        assert!(not_proved(checked(
            ctx,
            "limit",
            &inputs,
            Value::Expr(int(ctx, 1))
        )));
        Ok(())
    });
}

#[test]
fn b5_the_most_negative_exponent_is_not_one() {
    with_ctx(|ctx| {
        let Ok(huge) = ctx.power(int(ctx, 2), int(ctx, i64::MIN)) else {
            return Ok(());
        };
        let claim = relation(ctx, BuiltinFunction::Equal, huge, int(ctx, 1));
        assert!(not_proved(check_claim(ctx, claim)));
        Ok(())
    });
}

#[test]
fn b7_an_unevaluated_limit_must_be_of_the_problem() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let sin = call(ctx, "sin", &[x]);
        let expression = times(ctx, sin, ctx.power(x, int(ctx, -1))?);
        let cos = call(ctx, "cos", &[x]);
        let other = call(ctx, "limit", &[cos, x, int(ctx, 7)]);
        let inputs = [
            Value::Expr(expression),
            Value::Expr(x),
            Value::Expr(int(ctx, 0)),
            Value::Text("both".into()),
        ];
        assert!(not_proved(checked(
            ctx,
            "limit",
            &inputs,
            Value::Expr(other)
        )));
        Ok(())
    });
}

#[test]
fn b8_large_exponents_do_not_hide_the_variable() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let big = power(ctx, x, 5000);
        let degree = |claimed: i64| {
            checked(
                ctx,
                "degree",
                &[Value::Expr(big), Value::List(vec![Value::Expr(x)])],
                Value::Integer(Integer::from_i64(claimed)),
            )
        };
        assert!(not_proved(degree(0)));
        let x_minus_1 = add(ctx, &[x, int(ctx, -1)]);
        assert!(not_proved(checked(
            ctx,
            "pseudo_remainder",
            &[Value::Expr(big), Value::Expr(x_minus_1), Value::Expr(x)],
            Value::Expr(big)
        )));
        let big_plus_1 = add(ctx, &[big, int(ctx, 1)]);
        assert!(not_proved(checked(
            ctx,
            "resultant",
            &[
                Value::Expr(big_plus_1),
                Value::Expr(x_minus_1),
                Value::Expr(x)
            ],
            Value::Expr(big_plus_1)
        )));
        let big_plus_x = add(ctx, &[big, x]);
        assert!(not_proved(checked(
            ctx,
            "discriminant",
            &[Value::Expr(big_plus_x), Value::Expr(x)],
            Value::Expr(int(ctx, 1))
        )));
        Ok(())
    });
}

#[test]
fn b9_a_certificate_claim_is_bound_to_its_payload() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let claim = relation(ctx, BuiltinFunction::Equal, int(ctx, 1), int(ctx, 2));
        assert!(not_proved(certificate(ctx, "expansion", claim, vec![x, x])));
        Ok(())
    });
}

#[test]
fn b10_a_non_square_matrix_has_no_determinant() {
    with_ctx(|ctx| {
        let row = tuple(ctx, &[int(ctx, 1), int(ctx, 2), int(ctx, 3)]);
        let matrix = call(ctx, "matrix", &[row, row]);
        assert!(not_proved(checked(
            ctx,
            "determinant",
            &[Value::Expr(matrix)],
            Value::Expr(int(ctx, 0))
        )));
        Ok(())
    });
}

#[test]
fn b13_sign_is_not_continuous_at_zero() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let sign = call(ctx, "sign", &[power(ctx, x, 8)]);
        let expression = add(ctx, &[int(ctx, 1), sign]);
        let inputs = [
            Value::Expr(expression),
            Value::Expr(x),
            Value::Expr(int(ctx, 0)),
            Value::Text("both".into()),
        ];
        assert!(not_proved(checked(
            ctx,
            "limit",
            &inputs,
            Value::Expr(int(ctx, 1))
        )));
        Ok(())
    });
}

#[test]
// The reading fix this relies on (a reciprocal of the zero polynomial is
// not read) is guarded on every gate by the b1 tests.
#[ignore = "slow: once the exact reading declines, every sample point evaluates 0^x"]
fn b14_an_antiderivative_is_not_proved_through_a_zero_reciprocal() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "PositiveReals");
        // (x+1)^3 - x^3 - 3x^2 - 3x - 1, unexpanded.
        let cube = power(ctx, add(ctx, &[x, int(ctx, 1)]), 3);
        let d = add(
            ctx,
            &[
                cube,
                times(ctx, int(ctx, -1), power(ctx, x, 3)),
                times(ctx, int(ctx, -3), power(ctx, x, 2)),
                times(ctx, int(ctx, -3), x),
                int(ctx, -1),
            ],
        );
        let result = ctx.power(d, x)?;
        assert!(not_proved(checked(
            ctx,
            "integrate",
            &[Value::Expr(int(ctx, 1)), Value::Expr(x)],
            Value::Expr(result)
        )));
        Ok(())
    });
}

/// `solve(equation, [x])` with its solution cases replaced by `cases`.
fn solve_answered(ctx: &Ctx<'_>, equation: Expr, x: Expr, cases: Expr) -> Result<Expr, Error> {
    let Value::Expr(solved) = ctx.call_named(
        "solve",
        &[
            Value::Expr(equation),
            Value::List(vec![Value::Expr(x)]),
            Value::Text("auto".into()),
        ],
    )?
    else {
        panic!("solve gives an expression");
    };
    let solved = ctx.force(solved)?;
    let NodeView::Call {
        function,
        arguments: &[first, listed, _],
    } = ctx.view(solved)?
    else {
        panic!("a solution has three parts");
    };
    ctx.construct(function, &[first, listed, cases])
}

fn solve_level(
    ctx: &Ctx<'_>,
    equation: Expr,
    x: Expr,
    answer: Expr,
) -> Result<EvidenceLevel, Error> {
    checked(
        ctx,
        "solve",
        &[
            Value::Expr(equation),
            Value::List(vec![Value::Expr(x)]),
            Value::Text("auto".into()),
        ],
        Value::Expr(answer),
    )
}

#[test]
fn b6_a_real_solution_set_missing_a_root_is_not_proved() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let equation = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        let only_one = call(ctx, "FiniteSet", &[int(ctx, 1)]);
        let answer = solve_answered(ctx, equation, x, only_one)?;
        assert!(not_proved(solve_level(ctx, equation, x, answer)));
        Ok(())
    });
}

#[test]
fn b6_an_interval_is_not_a_checked_solution_set() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let equation = add(ctx, &[x, int(ctx, -5)]);
        let interval = {
            let closed = ctx.construct_builtin(BuiltinFunction::False, &[])?;
            call(ctx, "Interval", &[int(ctx, 0), int(ctx, 1), closed, closed])
        };
        let answer = solve_answered(ctx, equation, x, interval)?;
        assert!(not_proved(solve_level(ctx, equation, x, answer)));
        Ok(())
    });
}

#[test]
// The shared fix (Atoms::polynomial declines a cancelled atom) is guarded
// on every gate by b11_a_gcd_result_only_atom_keeps_its_domain.
#[ignore = "slow: once the exact reading declines, the claim is sampled in x and y"]
fn b11_a_result_only_atom_keeps_its_domain() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let log = call(ctx, "log", &[y]);
        // prem(x^2, x - 1, x) = 1, claimed as 1 + log(y)*D with D an
        // unexpanded zero: undefined at y = 0.
        let d = hidden_zero(ctx, x, 1);
        let claimed = add(ctx, &[int(ctx, 1), times(ctx, log, d)]);
        let x_minus_1 = add(ctx, &[x, int(ctx, -1)]);
        assert!(not_proved(checked(
            ctx,
            "pseudo_remainder",
            &[
                Value::Expr(power(ctx, x, 2)),
                Value::Expr(x_minus_1),
                Value::Expr(x)
            ],
            Value::Expr(claimed)
        )));
        Ok(())
    });
}

#[test]
fn b6_a_parametric_solution_set_missing_a_root_is_not_proved() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let a = symbol(ctx, "a");
        // x^2 - a answered by {sqrt(a)}, without -sqrt(a).
        let equation = add(ctx, &[power(ctx, x, 2), times(ctx, int(ctx, -1), a)]);
        let half = fraction(ctx, 1, 2);
        let root = ctx.power(a, half)?;
        let only_one = call(ctx, "FiniteSet", &[root]);
        let answer = solve_answered(ctx, equation, x, only_one)?;
        assert!(not_proved(solve_level(ctx, equation, x, answer)));
        Ok(())
    });
}

#[test]
fn b6_two_forms_of_one_root_do_not_pass_the_count() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        // x^2 - 6x + 7 has roots 3 ± sqrt(2); the answer lists 3 + sqrt(2)
        // twice, the second time as (1 + sqrt(2))^2 - sqrt(2).
        let equation = add(
            ctx,
            &[power(ctx, x, 2), times(ctx, int(ctx, -6), x), int(ctx, 7)],
        );
        let root2 = ctx.power(int(ctx, 2), fraction(ctx, 1, 2))?;
        let first = add(ctx, &[int(ctx, 3), root2]);
        let second = add(
            ctx,
            &[
                power(ctx, add(ctx, &[int(ctx, 1), root2]), 2),
                times(ctx, int(ctx, -1), root2),
            ],
        );
        assert_ne!(first, second);
        let members = call(ctx, "FiniteSet", &[first, second]);
        let answer = solve_answered(ctx, equation, x, members)?;
        assert!(not_proved(solve_level(ctx, equation, x, answer)));
        Ok(())
    });
}

#[test]
fn b6_a_guarded_zero_residual_is_not_exactly_zero() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        // x = 0 answered by {0 where y != 0}: at y = 0 the root is missing.
        let guard = relation(ctx, BuiltinFunction::NotEqual, y, int(ctx, 0));
        let Ok(guarded) = assume(ctx, int(ctx, 0), guard) else {
            return Ok(());
        };
        let members = call(ctx, "FiniteSet", &[guarded]);
        let answer = solve_answered(ctx, x, x, members)?;
        assert!(not_proved(solve_level(ctx, x, x, answer)));
        Ok(())
    });
}

#[test]
fn a_case_combination_requires_definedness_on_the_variety() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let a = symbol(ctx, "a");
        let b = symbol(ctx, "b");
        let c = symbol(ctx, "c");
        let condition = relation(ctx, BuiltinFunction::Equal, a, b);
        let diff = add(ctx, &[a, times(ctx, int(ctx, -1), b)]);
        let verify = |value| {
            let members = call(ctx, "FiniteSet", &[value]);
            let cases = ctx.construct_builtin(BuiltinFunction::Piecewise, &[members, condition])?;
            solve_level(ctx, x, x, solve_answered(ctx, x, x, cases)?)
        };
        // c(a-b) is in the case ideal, but dividing by the identically
        // vanishing a²-b² would make the proposed member undefined.
        let value = times(ctx, c, diff);
        assert_eq!(verify(value)?, EvidenceLevel::NumericallyChecked);
        let denominator = add(
            ctx,
            &[power(ctx, a, 2), times(ctx, int(ctx, -1), power(ctx, b, 2))],
        );
        assert!(not_accepted(verify(times(
            ctx,
            value,
            power(ctx, denominator, -1)
        ))));
        Ok(())
    });
}

#[test]
fn a_pole_is_not_a_solution_even_when_its_numerator_vanishes() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let xm1 = add(ctx, &[x, int(ctx, -1)]);
        let x2m1 = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        let e = times(ctx, x2m1, power(ctx, xm1, -1));
        let roots = call(ctx, "FiniteSet", &[int(ctx, -1), int(ctx, 1)]);
        let answer = call(
            ctx,
            "solution",
            &[tuple(ctx, &[e]), tuple(ctx, &[x]), roots],
        );
        assert!(not_accepted(solve_level(ctx, e, x, answer)));
        Ok(())
    });
}

#[test]
fn b6_a_residual_denominator_may_vanish_on_the_case() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let a = symbol(ctx, "a");
        let b = symbol(ctx, "b");
        // x = 0 where a = 0, answered by {a/(a + b)}: its numerator lies in
        // the ideal of a, but it is undefined at a = b = 0.
        let value = times(ctx, a, ctx.power(add(ctx, &[a, b]), int(ctx, -1))?);
        let members = call(ctx, "FiniteSet", &[value]);
        let condition = relation(ctx, BuiltinFunction::Equal, a, int(ctx, 0));
        let cases = ctx.construct_builtin(BuiltinFunction::Piecewise, &[members, condition])?;
        let answer = solve_answered(ctx, x, x, cases)?;
        assert!(not_proved(solve_level(ctx, x, x, answer)));
        Ok(())
    });
}

#[test]
fn b11_a_gcd_result_only_atom_keeps_its_domain() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let y = symbol(ctx, "y");
        let log = call(ctx, "log", &[y]);
        // gcd(x^2 - 1, x - 1) = x - 1, claimed as x - 1 + log(y)*D with D
        // an unexpanded zero: undefined at y = 0.
        let d = hidden_zero(ctx, x, 1);
        let x_minus_1 = add(ctx, &[x, int(ctx, -1)]);
        let claimed = add(ctx, &[x_minus_1, times(ctx, log, d)]);
        let square = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        assert!(not_proved(checked(
            ctx,
            "gcd",
            &[Value::Expr(square), Value::Expr(x_minus_1)],
            Value::Expr(claimed)
        )));
        Ok(())
    });
}

// Evidence downgrading must not turn a refutable answer into an accepted,
// numerically checked one.
fn not_accepted(result: Result<EvidenceLevel, Error>) -> bool {
    !matches!(
        result,
        Ok(EvidenceLevel::NumericallyChecked
            | EvidenceLevel::VerinProved
            | EvidenceLevel::LeanCertified)
    )
}

#[test]
fn a_derivative_identity_cannot_use_a_function_zero_denominator() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let sine = power(ctx, call(ctx, "sin", &[x]), 2);
        let cosine = power(ctx, call(ctx, "cos", &[x]), 2);
        let trig_zero = add(ctx, &[sine, cosine, int(ctx, -1)]);
        let radical = ctx.power(int(ctx, 2), fraction(ctx, 1, 2))?;
        let radical_zero = add(
            ctx,
            &[
                power(ctx, add(ctx, &[int(ctx, 1), radical]), 2),
                int(ctx, -3),
                times(ctx, int(ctx, -2), radical),
            ],
        );
        for d in [trig_zero, radical_zero] {
            let reciprocal = power(ctx, d, -1);
            let primitive = add(ctx, &[x, reciprocal]);
            assert!(not_accepted(checked(
                ctx,
                "integrate",
                &[Value::Expr(int(ctx, 1)), Value::Expr(x)],
                Value::Expr(primitive)
            )));
        }
        // Keep the numerator unexpanded so construction does not cancel
        // the reciprocal before the checker sees it.
        let twice_zero = add(
            ctx,
            &[
                times(ctx, int(ctx, 2), sine),
                times(ctx, int(ctx, 2), cosine),
                int(ctx, -2),
            ],
        );
        let primitive = times(ctx, times(ctx, x, twice_zero), power(ctx, trig_zero, -1));
        assert!(not_accepted(checked(
            ctx,
            "integrate",
            &[Value::Expr(call(ctx, "exp", &[x])), Value::Expr(x)],
            Value::Expr(primitive)
        )));
        Ok(())
    });
}

#[test]
fn a_solution_set_cannot_include_roots_outside_the_unknowns_domain() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "PositiveReals");
        let e = add(ctx, &[power(ctx, x, 2), int(ctx, -1)]);
        let both = call(ctx, "FiniteSet", &[int(ctx, -1), int(ctx, 1)]);
        assert!(not_accepted(solve_level(
            ctx,
            e,
            x,
            solve_answered(ctx, e, x, both)?
        )));
        let y = member(ctx, "y", "Reals");
        let e = add(ctx, &[power(ctx, y, 2), int(ctx, 1)]);
        let i = ctx.power(int(ctx, -1), fraction(ctx, 1, 2))?;
        let both = call(ctx, "FiniteSet", &[i, times(ctx, int(ctx, -1), i)]);
        assert!(not_accepted(solve_level(
            ctx,
            e,
            y,
            solve_answered(ctx, e, y, both)?
        )));
        Ok(())
    });
}

#[test]
fn an_empty_answer_to_a_solvable_system_is_not_accepted() {
    with_ctx(|ctx| {
        let (x, y) = (symbol(ctx, "x"), symbol(ctx, "y"));
        let inputs = [
            Value::Expr(ctx.construct_builtin(
                BuiltinFunction::And,
                &[
                    relation(ctx, BuiltinFunction::Equal, x, y),
                    relation(ctx, BuiltinFunction::Equal, add(ctx, &[x, y]), int(ctx, 2)),
                ],
            )?),
            Value::List(vec![Value::Expr(x), Value::Expr(y)]),
            Value::Text("auto".into()),
        ];
        let Value::Expr(result) = ctx.call_named("solve", &inputs)? else {
            panic!("expected solution expression");
        };
        let result = ctx.force(result)?;
        let NodeView::Call {
            function,
            arguments: &[problem, variables, _],
        } = ctx.view(result)?
        else {
            panic!("expected solution");
        };
        let empty = call(ctx, "FiniteSet", &[]);
        let answer = ctx.construct(function, &[problem, variables, empty])?;
        assert!(not_accepted(checked(
            ctx,
            "solve",
            &inputs,
            Value::Expr(answer)
        )));
        Ok(())
    });
}

#[test]
fn a_zero_radius_box_in_a_limit_is_still_numerical() {
    with_ctx(|ctx| {
        let x = symbol(ctx, "x");
        let zero = int(ctx, 0);
        let one = int(ctx, 1);
        let limit = |expression| {
            checked(
                ctx,
                "limit",
                &[
                    Value::Expr(expression),
                    Value::Expr(x),
                    Value::Expr(zero),
                    Value::Text("both".into()),
                ],
                Value::Expr(one),
            )
        };
        // cosh(0) still needs a box. exp now has a separate extracted
        // germ proof; neither evaluator promotes a zero-radius box.
        assert_eq!(
            limit(call(ctx, "cosh", &[x]))?,
            EvidenceLevel::NumericallyChecked
        );
        assert_eq!(limit(call(ctx, "exp", &[x]))?, EvidenceLevel::VerinProved);
        assert_eq!(limit(ctx.add(one, x)?)?, EvidenceLevel::VerinProved);
        Ok(())
    });
}
