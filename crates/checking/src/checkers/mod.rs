//! Checkers: confirm a result independently of the code that produced it,
//! by evaluation at sample points: exactly in complex rationals where
//! possible, and as guaranteed complex boxes where not (functions with an
//! `"enclosure"` registry property, irrational powers).
//!
//! Evidence levels: a structurally trivial claim (`e = e`) is
//! `CedarProved`; a claim with no symbols decided by one exact evaluation
//! is `CedarProved`, by boxes only `NumericallyChecked`; otherwise agreeing
//! sample points (exact, or overlapping narrow boxes) give
//! `NumericallyChecked`, and too few points `Inconclusive`. A failing point
//! (unequal exact values, or disjoint boxes where both sides are defined)
//! raises `ClaimRefuted`: a bug in Cedar.

mod boxes;
mod compare;
pub mod derivatives;
mod enclosures;
mod evaluate;
mod gaussian;
mod lifted;
pub mod limits;
pub mod matrices;
mod piecewise;
mod points;
mod polynomial;
pub mod roots;
mod sampling;
pub mod solutions;
mod truth;
mod undefined;

use cedar_kernel::{
    BuiltinFunction, Certificate, Checker, ConstructionStep, Ctx, Error, EvidenceLevel, Expr,
    NodeView, RegistrationError, RegistryBuilder, Truth, Value,
};

use crate::certificate::{
    DEGREE, DISCRIMINANT, EXPANSION, FACTORIZATION, GCD_COFACTORS, LIFTED_DEFINITIONS,
    PSEUDO_DIVISION, RESULTANT, REWRITE_CHAIN, SUBRESULTANT_SEQUENCE, claim, rewrite_chain,
    rewrite_chain_steps, step_conditions,
};
use crate::theorems::is_known_theorem;
use compare::{Agreement, agreement};
use evaluate::{Evaluation, Evaluator};
use sampling::{Outcome, Verdict, check_at_points, refuted};

/// Each certified operation and its checker, as the declarations name them.
/// The certificate kind and checker of `convert_units`: both sides read as
/// exact monomials in coherent SI units.
pub const UNIT_CONVERSION: &str = "unit_conversion";

pub const CHECKERS: &[(&str, &str)] = &[
    ("cancel", POLYNOMIAL_IDENTITY),
    ("expand", POLYNOMIAL_IDENTITY),
    ("factor", POLYNOMIAL_IDENTITY),
    ("gcd", GCD_COFACTORS),
    ("together", POLYNOMIAL_IDENTITY),
    ("pseudo_remainder", PSEUDO_DIVISION),
    ("resultant", SYLVESTER_DETERMINANTS),
    ("discriminant", SYLVESTER_DETERMINANTS),
    ("subresultants", SYLVESTER_DETERMINANTS),
    ("degree", DEGREE_COUNT),
    ("groebner_basis", polynomial::groebner::BUCHBERGER_CRITERION),
    ("reduce", polynomial::groebner::BUCHBERGER_CRITERION),
    ("is_in_ideal", polynomial::groebner::BUCHBERGER_CRITERION),
    (
        "is_zero_dimensional",
        polynomial::groebner::BUCHBERGER_CRITERION,
    ),
    ("characteristic_polynomial", matrices::MATRIX_AT_POINTS),
    ("determinant", matrices::MATRIX_AT_POINTS),
    ("inverse", matrices::MATRIX_AT_POINTS),
    ("linear_solve", matrices::MATRIX_AT_POINTS),
    ("matrix_power", matrices::MATRIX_AT_POINTS),
    ("echelon_form", matrices::MATRIX_AT_POINTS),
    ("row_space", matrices::MATRIX_AT_POINTS),
    ("column_space", matrices::MATRIX_AT_POINTS),
    ("cofactor", matrices::MATRIX_AT_POINTS),
    ("cofactor_matrix", matrices::MATRIX_AT_POINTS),
    ("adjugate", matrices::MATRIX_AT_POINTS),
    ("is_nilpotent", matrices::MATRIX_AT_POINTS),
    ("null_space", matrices::MATRIX_AT_POINTS),
    ("pivot_columns", matrices::MATRIX_AT_POINTS),
    ("rank", matrices::MATRIX_AT_POINTS),
    ("row_reduce", matrices::MATRIX_AT_POINTS),
    ("derivative", derivatives::TAYLOR_AT_POINTS),
    ("jacobian", derivatives::TAYLOR_AT_POINTS),
    ("series_expansion", derivatives::series::TAYLOR_COEFFICIENTS),
    ("integrate", derivatives::TAYLOR_AT_POINTS),
    ("limit", limits::LIMIT_LEADING_TERMS),
    ("assume", REWRITE_CHAIN),
    ("replace_matching", REWRITE_CHAIN),
    ("simplify", REWRITE_CHAIN),
    ("lift_repeated", lifted::SUBSTITUTE_BACK),
    // Registered by cedar-units, which owns the catalogue's exact scales;
    // see docs/design/units.md.
    ("convert_units", UNIT_CONVERSION),
    ("root_of", roots::ROOT_COUNTS),
    ("minimal_polynomial", roots::minimal::KIND),
    ("to_root", roots::minimal::KIND),
    ("all_roots", roots::ROOT_COUNTS),
    ("real_roots", roots::ROOT_COUNTS),
    ("solve", solutions::SUBSTITUTE_SOLUTIONS),
];

/// The checker of `expand`, `factor`, `cancel`, and `together`.
pub const POLYNOMIAL_IDENTITY: &str = "polynomial_identity";
/// The checker of `resultant`, `discriminant`, and `subresultants`.
pub const SYLVESTER_DETERMINANTS: &str = "sylvester_determinants";
/// The checker of `degree`.
pub const DEGREE_COUNT: &str = "degree_count";

/// Each checked operation with its checker. Checkers are attached only to
/// operations the registry implements, so registries without an area build.
pub(crate) const CHECKERS_BY_OPERATION: &[(&str, Checker)] = &[
    ("expand", polynomial::check_expand),
    ("factor", polynomial::check_factor),
    ("cancel", polynomial::check_cancel),
    ("together", polynomial::check_together),
    ("gcd", polynomial::check_gcd),
    ("pseudo_remainder", polynomial::check_pseudo_remainder),
    ("resultant", polynomial::check_resultant),
    ("discriminant", polynomial::check_discriminant),
    ("subresultants", polynomial::check_subresultants),
    ("degree", polynomial::check_degree),
    ("groebner_basis", polynomial::groebner::check_groebner_basis),
    ("reduce", polynomial::groebner::check_reduce),
    (
        "is_in_ideal",
        polynomial::groebner::check_through_certificate,
    ),
    (
        "is_zero_dimensional",
        polynomial::groebner::check_through_certificate,
    ),
    ("simplify", check_simplify),
    ("assume", check_assume),
    ("replace_matching", check_replace_matching),
    ("lift_repeated", lifted::check_lift_repeated),
    ("derivative", derivatives::check_derivative),
    ("jacobian", derivatives::check_jacobian),
    ("series_expansion", derivatives::series::check_series),
    ("integrate", derivatives::check_integrate),
    ("limit", limits::check_limit),
    ("root_of", roots::check_roots),
    ("minimal_polynomial", roots::minimal::operation),
    ("to_root", roots::minimal::operation),
    ("all_roots", roots::check_roots),
    ("real_roots", roots::check_roots),
    ("solve", solutions::check_solve),
];

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    for (operation, checker) in CHECKERS_BY_OPERATION
        .iter()
        .chain(matrices::CHECKERS_BY_OPERATION)
    {
        builder.checker_if_registered(operation, *checker);
    }
    Ok(())
}

/// The Gröbner basis certificate kinds.
pub(crate) fn polynomial_groebner_kinds() -> &'static [&'static str] {
    polynomial::groebner::KINDS
}

/// Every operation this crate checks, for tests that the names are real.
pub fn checked_operations() -> impl Iterator<Item = &'static str> {
    CHECKERS_BY_OPERATION
        .iter()
        .chain(matrices::CHECKERS_BY_OPERATION)
        .map(|(operation, _)| *operation)
}

fn split_guards<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<(Expr, &'w [Expr]), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[]),
    })
}

/// `simplify(expression) = result`: equal wherever `expression` is defined.
fn check_simplify(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let [Value::Expr(expression)] = inputs else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Value::Expr(result) = output else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if expression == result {
        return Ok(EvidenceLevel::CedarProved);
    }
    let roots = [*expression, *result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        equation_at_point(evaluator, Truth::True, *expression, *result)
    })?;
    finish(
        ctx,
        outcome,
        &roots,
        || claim(ctx, "simplify", inputs, output),
        "a simplification",
    )
}

/// `assume(expression, condition) = result`: equal where `expression` is
/// defined and `condition` holds, and undefined where `condition` fails.
fn check_assume(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let [Value::Expr(expression), Value::Expr(condition)] = inputs else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Value::Expr(result) = output else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let roots = [*expression, *condition, *result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let holds = evaluator.truth(*condition)?;
        if holds == Truth::False {
            // The result carries the condition as a guard.
            return Ok(match evaluator.value(*result)? {
                value if value.is_value() => Verdict::Fails,
                Evaluation::Undecided => Verdict::Undecided,
                _ => Verdict::Skip,
            });
        }
        equation_at_point(evaluator, holds, *expression, *result)
    })?;
    finish(
        ctx,
        outcome,
        &roots,
        || claim(ctx, "assume", inputs, output),
        "an assumption",
    )
}

/// `replace_matching(expression, rules, ...) = result`: equal given the
/// rules' equations. User rules need not be true, so a point where the two
/// sides differ refutes a rule, not Cedar: the level is then
/// `Inconclusive`, never `ClaimRefuted`.
fn check_replace_matching(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let (Some(Value::Expr(expression)), Value::Expr(result)) = (inputs.first(), output) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if expression == result {
        return Ok(EvidenceLevel::CedarProved);
    }
    let roots = [*expression, *result];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        equation_at_point(evaluator, Truth::True, *expression, *result)
    })?;
    Ok(match outcome {
        Outcome::Level(level) => level,
        Outcome::Refuted(_) => EvidenceLevel::Inconclusive,
    })
}

/// Where `left` is defined (and `given` is true), `right` must be defined
/// and equal to it.
fn equation_at_point(
    evaluator: &mut Evaluator<'_, '_>,
    given: Truth,
    left: Expr,
    right: Expr,
) -> Result<Verdict, Error> {
    if given != Truth::True {
        return Ok(Verdict::Skip);
    }
    let expected = evaluator.value(left)?;
    agrees(evaluator, &expected, right)
}

/// Where `expected` is defined, `actual` must be defined and equal to it.
fn agrees(
    evaluator: &mut Evaluator<'_, '_>,
    expected: &Evaluation,
    actual: Expr,
) -> Result<Verdict, Error> {
    match expected {
        Evaluation::Undecided => return Ok(Verdict::Undecided),
        value if !value.is_value() => return Ok(Verdict::Skip),
        _ => {}
    }
    let actual = match evaluator.value(actual)? {
        Evaluation::Undefined => return Ok(Verdict::Fails),
        Evaluation::Undecided => return Ok(Verdict::Undecided),
        Evaluation::Unknown => return Ok(Verdict::Skip),
        value => value,
    };
    let (precision, run) = (evaluator.precision(), evaluator.ctx.run());
    Ok(match agreement(expected, &actual, precision, run)? {
        Agreement::Equal => Verdict::Holds,
        Agreement::Consistent => Verdict::HoldsApproximately,
        Agreement::Different => Verdict::Fails,
        Agreement::Undecided => Verdict::Undecided,
    })
}

fn finish(
    ctx: &Ctx<'_>,
    outcome: Outcome,
    roots: &[Expr],
    claim: impl FnOnce() -> Result<Expr, Error>,
    what: &str,
) -> Result<EvidenceLevel, Error> {
    match outcome {
        Outcome::Level(level) => Ok(level),
        Outcome::Refuted(point) => Err(refuted(ctx, claim()?, &point, roots, what)?),
    }
}

/// Checks a claim (a condition, as certificates state them) where its
/// guards hold. `implies(given, body)` is checked where `given` holds.
pub fn check_claim(ctx: &Ctx<'_>, claim: Expr) -> Result<EvidenceLevel, Error> {
    let (statement, guards) = split_guards(ctx, claim)?;
    let (given, equation) = match ctx.view(statement)? {
        NodeView::Call {
            function,
            arguments: &[given, body],
        } if function == BuiltinFunction::Implies.id() => (Some(given), body),
        _ => (None, statement),
    };
    let NodeView::Call {
        function,
        arguments: &[left, right],
    } = ctx.view(equation)?
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if function != BuiltinFunction::Equal.id() {
        return Ok(EvidenceLevel::Unsupported);
    }
    if left == right {
        return Ok(EvidenceLevel::CedarProved);
    }
    let roots = [claim];
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        let mut holds = evaluator.all(guards)?;
        if let (Truth::True, Some(given)) = (holds, given) {
            holds = evaluator.truth(given)?;
        }
        equation_at_point(evaluator, holds, left, right)
    })?;
    finish(ctx, outcome, &roots, || Ok(claim), "a certificate's claim")
}

/// Checks one construction step: `function(arguments) = output` wherever
/// the input is defined and the step's conditions hold.
pub fn check_step(ctx: &Ctx<'_>, step: &ConstructionStep) -> Result<EvidenceLevel, Error> {
    let conditions = step_conditions(ctx, step)?;
    let mut roots = step.arguments.clone();
    roots.push(step.output);
    roots.extend_from_slice(&conditions);
    let outcome = check_at_points(ctx, &roots, |evaluator| {
        if evaluator.all(&conditions)? != Truth::True {
            return Ok(Verdict::Skip);
        }
        let expected = evaluator.call(step.function, &step.arguments)?;
        agrees(evaluator, &expected, step.output)
    })?;
    let describe = || {
        let certificate = rewrite_chain(ctx, step.output, std::slice::from_ref(step))?;
        Ok(certificate.payload[0])
    };
    finish(ctx, outcome, &roots, describe, "a construction step")
}

/// The index of the first step the checker refutes, if any.
pub fn first_refuted(ctx: &Ctx<'_>, steps: &[ConstructionStep]) -> Result<Option<usize>, Error> {
    for (index, step) in steps.iter().enumerate() {
        match check_step(ctx, step) {
            Ok(_) => {}
            Err(Error {
                kind: cedar_kernel::ErrorKind::ClaimRefuted { .. },
                ..
            }) => return Ok(Some(index)),
            Err(error) => return Err(error),
        }
    }
    Ok(None)
}

/// Checks a certificate: its kind must be one this crate checks, every
/// cited theorem must exist in Cedar's Lean library (otherwise `Failed`),
/// every step must hold, and the level is the claim's.
///
/// `expansion` and `factorization` payloads are `[input, result]`, checked
/// as an identity with equal domains; `gcd_cofactors` payloads are
/// `[a, b, g, a / g, b / g]`, optionally with Bézout coefficients `[s, t]`.
/// The other algebra kinds' payloads are listed with their names in
/// `certificate`.
pub fn check_certificate(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<EvidenceLevel, Error> {
    let kind = |name: &str| ctx.registry().certificate_kind(name) == Some(certificate.kind);
    if kind(EXPANSION) || kind(FACTORIZATION) {
        let &[input, result] = certificate.payload.as_slice() else {
            return Ok(EvidenceLevel::Failed);
        };
        return polynomial::identity(ctx, input, result, || Ok(certificate.claim));
    }
    let payload = certificate.payload.as_slice();
    if kind(GCD_COFACTORS) {
        return polynomial::check_gcd_payload(ctx, payload);
    }
    if kind(PSEUDO_DIVISION) {
        return polynomial::check_pseudo_division_payload(ctx, payload);
    }
    if kind(RESULTANT) {
        return polynomial::check_resultant_payload(ctx, payload);
    }
    if kind(DISCRIMINANT) {
        return polynomial::check_discriminant_payload(ctx, payload);
    }
    if kind(SUBRESULTANT_SEQUENCE) {
        return polynomial::check_subresultant_payload(ctx, payload);
    }
    if kind(DEGREE) {
        return polynomial::check_degree_payload(ctx, payload);
    }
    if kind(polynomial::groebner::GROEBNER_BASIS) {
        return polynomial::groebner::check_groebner_payload(ctx, payload);
    }
    if kind(polynomial::groebner::POLYNOMIAL_REDUCTION) {
        return polynomial::groebner::check_reduction_payload(ctx, payload);
    }
    if kind(polynomial::groebner::IDEAL_MEMBERSHIP) {
        return polynomial::groebner::check_membership_payload(ctx, payload);
    }
    if kind(LIFTED_DEFINITIONS) {
        return lifted::check_lifted_payload(ctx, payload);
    }
    if kind(derivatives::DERIVATIVE) {
        return derivatives::check_derivative_payload(ctx, payload, certificate.claim);
    }
    if kind(derivatives::JACOBIAN) {
        return derivatives::check_jacobian_payload(ctx, payload, certificate.claim);
    }
    if kind(derivatives::series::SERIES_EXPANSION) {
        return derivatives::series::check_series_payload(ctx, payload, certificate.claim);
    }
    if kind(limits::LIMIT) {
        return limits::check_limit_payload(ctx, payload);
    }
    if kind(derivatives::obstruction::KIND) {
        return derivatives::obstruction::check(ctx, certificate);
    }
    if kind(derivatives::ANTIDERIVATIVE) {
        return derivatives::check_antiderivative_payload(ctx, payload, certificate.claim);
    }
    if kind(roots::minimal::KIND) {
        return roots::minimal::certificate(ctx, payload);
    }
    if kind(roots::ROOT_ISOLATION) {
        return roots::check_isolation_payload(ctx, payload);
    }
    if kind(solutions::SOLUTION_SET) {
        return solutions::check_payload(ctx, payload);
    }
    if let Some(name) = ctx
        .registry()
        .certificate_kind_descriptor(certificate.kind)
        .map(|descriptor| descriptor.name.as_str())
        && let Some(level) = matrices::check_matrix_certificate(ctx, name, &certificate.payload)
    {
        return level;
    }
    if !kind(REWRITE_CHAIN) {
        return Ok(EvidenceLevel::Unsupported);
    }
    if !certificate
        .cites
        .iter()
        .all(|theorem| is_known_theorem(&theorem.0))
    {
        return Ok(EvidenceLevel::Failed);
    }
    for step in rewrite_chain_steps(ctx, certificate)? {
        check_step(ctx, &step)?;
    }
    check_claim(ctx, certificate.claim)
}
