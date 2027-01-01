//! Checkers: confirm a result independently of the code that produced it,
//! by evaluation at sample points: exactly in complex rationals where
//! possible, and as guaranteed complex boxes where not (functions with an
//! `"enclosure"` registry property, irrational powers).
//!
//! Evidence levels: a structurally trivial claim (`e = e`) is
//! `VerinProved`; a claim with no symbols decided by one exact evaluation
//! is `VerinProved`, by boxes only `NumericallyChecked`; otherwise agreeing
//! sample points (exact, or overlapping narrow boxes) give
//! `NumericallyChecked`, and too few points `Inconclusive`. A failing point
//! (unequal exact values, or disjoint boxes where both sides are defined)
//! raises `ClaimRefuted`: a bug in Verin.

mod bessel;
mod boxes;
mod closed;
mod closed_numeric;
mod compare;
mod components;
mod constant_zero;
pub use closed_numeric::{ClosedEvaluation, ClosedRefinement, RealComponent, evaluate_closed};
pub use quadrature::{integrate_improper_real, integrate_real};
pub mod derivatives;
mod discrete;
mod enclosures;
mod evaluate;
mod gamma;
mod gaussian;
mod kronecker;
mod lifted;
pub mod limits;
pub mod matrices;
mod piecewise;
pub(crate) mod points;
mod poles;
pub(crate) mod polynomial;
mod power_content;
mod quadratic_circle;
mod quadrature;
mod radicals;
pub mod roots;
mod sampling;
pub mod solutions;
mod truth;
mod undefined;
pub(crate) mod witness;

use verin_kernel::{
    BuiltinFunction, Certificate, Checker, ConstructionStep, Ctx, Error, EvidenceLevel, Expr,
    NodeView, RegistrationError, RegistryBuilder, Truth, Value,
};

use crate::certificate::{
    REWRITE_CHAIN, claim, rewrite_chain, rewrite_chain_steps, step_conditions,
};
use closed::Request;
use compare::{Agreement, agreement};
use evaluate::{Evaluation, Evaluator};
use sampling::{Outcome, Verdict, check_property, refuted};
use verin_format::theorems::is_known_theorem;

/// Checks a certificate of one kind: its payload, and its claim where the
/// payload alone does not state it.
pub(crate) type CertificateChecker = fn(&Ctx<'_>, &Certificate) -> Result<EvidenceLevel, Error>;

/// Taylor sampling cannot replace the extracted derivative proof, even for constants.
fn sampled_evidence(level: EvidenceLevel) -> EvidenceLevel {
    match level {
        EvidenceLevel::VerinProved => EvidenceLevel::NumericallyChecked,
        other => other,
    }
}

/// What one checker module contributes. Each module declares its own
/// `CHECKS` and [`ALL`] lists the modules, so branches that add checkers to
/// different modules do not edit the same lines.
pub(crate) struct Checks {
    /// Whether the complete checker is backed by a Lean-proved extracted core.
    pub(crate) verified: bool,
    /// Each checked operation, its checker's name as the declarations spell
    /// it, and the checker (`None` when another crate attaches it).
    pub(crate) operations: &'static [(&'static str, &'static str, Option<Checker>)],
    /// Each certificate kind read (format version 1) and its checker
    /// (`None` when another crate checks it).
    pub(crate) certificates: &'static [(&'static str, Option<CertificateChecker>)],
}

/// Every checker module's checks, one line each, sorted. A new checker
/// module adds its `mod` line above and its line here; nothing else in this
/// file changes. Kinds and operations are registered in this order.
const ALL: &[&Checks] = &[
    &CHECKS,
    &derivatives::CHECKS,
    &derivatives::JACOBIAN_CHECKS,
    &derivatives::antiderivative::CHECKS,
    &derivatives::obstruction::CHECKS,
    &derivatives::series::CHECKS,
    &discrete::CHECKS,
    &lifted::CHECKS,
    &limits::CHECKS,
    &matrices::ADJUGATE,
    &matrices::CHARACTERISTIC,
    &matrices::EXACT,
    &polynomial::CHECKS,
    &polynomial::DEGREE_CHECKS,
    &polynomial::groebner::CHECKS,
    &roots::CHECKS,
    &roots::minimal::CHECKS,
    &solutions::CHECKS,
];

/// The certificate kind and checker of `convert_units`: both sides read as
/// exact monomials in coherent SI units.
pub const UNIT_CONVERSION: &str = "unit_conversion";

/// The checker of `expand`, `factor`, `cancel`, and `together`.
pub const POLYNOMIAL_IDENTITY: &str = "polynomial_identity";
/// The checker of `resultant`, `discriminant`, and `subresultants`.
pub const SYLVESTER_DETERMINANTS: &str = "sylvester_determinants";
/// The checker of `degree`.
pub const DEGREE_COUNT: &str = "degree_count";

/// The rewriting checks of this module, and `convert_units`, registered by
/// verin-units, which owns the catalogue's exact scales (see
/// docs/design/units.md).
const CHECKS: Checks = Checks {
    verified: false,
    operations: &[
        ("assume", REWRITE_CHAIN, Some(check_assume)),
        ("convert_units", UNIT_CONVERSION, None),
        (
            "replace_matching",
            REWRITE_CHAIN,
            Some(check_replace_matching),
        ),
        ("simplify", REWRITE_CHAIN, Some(check_simplify)),
    ],
    certificates: &[(UNIT_CONVERSION, None)],
};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let key = builder.property_key(verin_algebra::zero::CLOSED_ZERO);
    builder.function_property(
        BuiltinFunction::Add.id(),
        key,
        verin_kernel::PropertyValue::Native(constant_zero::check),
    )?;
    for checks in ALL {
        for &(operation, _, checker) in checks.operations {
            if let Some(checker) = checker {
                builder.checker_if_registered(operation, checker);
            }
        }
    }
    Ok(())
}

/// Every certificate kind a checker module reads (all format version 1).
pub(crate) fn certificate_kinds() -> impl Iterator<Item = &'static str> {
    ALL.iter()
        .flat_map(|checks| checks.certificates)
        .map(|&(kind, _)| kind)
}

/// Each certified operation and its checker's name, as the declarations
/// name them.
pub fn checkers() -> impl Iterator<Item = (&'static str, &'static str)> {
    ALL.iter()
        .flat_map(|checks| checks.operations)
        .map(|&(operation, checker, _)| (operation, checker))
}

/// Operations checked by a Lean-proved extracted checker (not merely by
/// a checker that uses some extracted arithmetic).
pub fn verified_checkers() -> impl Iterator<Item = &'static str> {
    ALL.iter()
        .filter(|checks| checks.verified)
        .flat_map(|checks| checks.operations)
        .filter_map(|&(operation, _, checker)| checker.map(|_| operation))
}

/// Every operation this crate checks, for tests that the names are real.
pub fn checked_operations() -> impl Iterator<Item = &'static str> {
    ALL.iter()
        .flat_map(|checks| checks.operations)
        .filter(|(_, _, checker)| checker.is_some())
        .map(|&(operation, _, _)| operation)
}

/// Every certificate kind that [`check_certificate`] can check, for tests
/// that each has a false certificate.
pub fn checked_certificate_kinds() -> impl Iterator<Item = &'static str> {
    ALL.iter()
        .flat_map(|checks| checks.certificates)
        .filter(|(_, checker)| checker.is_some())
        .map(|&(kind, _)| kind)
        .chain([REWRITE_CHAIN])
}

fn split_guards<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<(Expr, &'w [Expr]), Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => (value, conditions),
        _ => (e, &[]),
    })
}

/// Avoid hashing a registered name on the common path through built-ins.
fn has_name(ctx: &Ctx<'_>, head: verin_kernel::FunctionId, name: &str) -> bool {
    head > BuiltinFunction::Magnitude.id()
        && ctx
            .registry()
            .function_descriptor(head)
            .is_some_and(|d| d.name == name)
        && ctx.registry().function(name) == Some(head)
}

fn special_identity(ctx: &Ctx<'_>, input: Expr, output: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(input)?
    else {
        return Ok(false);
    };
    if function == BuiltinFunction::Multiply.id() {
        Ok(gamma::identity(ctx, arguments, output)?
            || components::sign_identity(ctx, arguments, output)?)
    } else if function == BuiltinFunction::Add.id() {
        bessel::adjacent(ctx, arguments, output)
    } else if has_name(ctx, function, "bessel_j") {
        bessel::parity(ctx, function, arguments, output)
    } else {
        Ok(false)
    }
}

/// `simplify(expression) = result`: equal wherever `expression` is defined.
fn check_simplify(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let [Value::Expr(expression), ..] = inputs else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Value::Expr(result) = output else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if exact_simplification(ctx, *expression, *result)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    let roots = [*expression, *result];
    let outcome = check_property(
        ctx,
        &roots,
        Request::Equation(&[], None, *expression, *result),
    )?;
    finish(
        ctx,
        outcome,
        &roots,
        || claim(ctx, "simplify", inputs, output),
        "a simplification",
    )
}

/// Exact, domain-preserving part of the simplification check. Callers
/// accepting only a proof need not run (and then discard) sampling.
#[inline]
pub fn exact_simplification(ctx: &Ctx<'_>, expression: Expr, result: Expr) -> Result<bool, Error> {
    exact_simplification_at(ctx, expression, result, MAX_BRANCH_DEPTH)
}

const MAX_BRANCH_DEPTH: u8 = 24;

fn exact_simplification_at(
    ctx: &Ctx<'_>,
    expression: Expr,
    result: Expr,
    depth: u8,
) -> Result<bool, Error> {
    if expression == result {
        return Ok(true);
    }
    if algebraic_zero_identity(ctx, expression, result)? {
        return Ok(true);
    }
    // Exactly, when both sides read as the same rational function of the
    // same atoms with the same domain (rational normalization, collecting).
    Ok(direct_elementary_definition(ctx, expression, result)?
        || polynomial::square_instance(ctx, expression, result)?
        || radicals::inverse_identity(ctx, expression, result)?
        || polynomial::radical_zero::identity(ctx, expression, result)?
        || polynomial::exponential_residual::identity(ctx, expression, result)?
        || radicals::real_rational_square(ctx, expression, result)?
        || polynomial::exact_identity(ctx, expression, result)?
        || polynomial::quadratic_quotient::identity(ctx, expression, result)?
        || quadratic_circle::identity(ctx, expression, result)?
        || polynomial::euler::zero_identity(ctx, expression, result)?
        || polynomial::positive_power_shift::identity(ctx, expression, result)?
        || polynomial::integer_period::constant_identity(ctx, expression, result)?
        || piecewise::scalar_lift_identity(ctx, expression, result, depth)?
        || match ctx.view(result)? {
            NodeView::Call {
                function,
                arguments: [z],
            } if function == BuiltinFunction::Magnitude.id() => {
                components::norm_identity(ctx, expression, *z)?
                    || radicals::mixed_square(ctx, expression, *z, true)?
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Piecewise.id() => {
                piecewise::branch_identity(ctx, expression, arguments, depth)?
                    || piecewise::zipped_identity(ctx, expression, arguments)?
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                radicals::identity(ctx, expression, arguments)?
                    || radicals::mixed_square(ctx, expression, result, false)?
            }
            NodeView::Call { function, .. } if function == BuiltinFunction::Power.id() => {
                radicals::principal_composition(ctx, expression, result)?
                    || radicals::square_root_quotient_step(ctx, expression, result)?
                    || radicals::inverse_nested_square(ctx, expression, result)?
                    || radicals::factored_root(ctx, expression, result)?
                    || roots::minimal::simplify_to_root(ctx, expression, result)?
                    || radicals::grouped_field(ctx, expression, result)?
            }
            NodeView::Call { function, .. } if function == BuiltinFunction::Multiply.id() => {
                radicals::grouped_field(ctx, expression, result)?
                    || radicals::square_root_quotient_step(ctx, expression, result)?
                    || power_content::candidate(ctx, expression)? == Some(result)
            }
            NodeView::Call { function, .. } if has_name(ctx, function, "root") => {
                roots::minimal::simplify_to_root(ctx, expression, result)?
            }
            NodeView::Call { function, .. } if has_name(ctx, function, "kronecker_delta") => {
                kronecker::idempotent(ctx, expression, result)?
            }
            NodeView::Integer(n) if n.to_i64() == Some(1) => kronecker::diagonal(ctx, expression)?,
            _ => false,
        }
        || special_identity(ctx, expression, result)?)
}

/// Internal bridge for proposing a zero with the exact simplification checker.
#[doc(hidden)]
pub fn exact_algebraic_zero(ctx: &Ctx<'_>, input: Expr) -> Result<bool, Error> {
    roots::zero::proves(ctx, input)
}

fn algebraic_zero_identity(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    let zero = |e| Ok::<_, Error>(matches!(ctx.view(e)?, NodeView::Integer(n) if n.is_zero()));
    if zero(right)? {
        exact_algebraic_zero(ctx, left)
    } else if zero(left)? {
        exact_algebraic_zero(ctx, right)
    } else {
        Ok(false)
    }
}

pub use radicals::square_root_quotient;

/// Internal proposal for extracting rational powers shared by summands.
#[doc(hidden)]
pub fn positive_power_content(ctx: &Ctx<'_>, factors: &[&[Expr]]) -> Result<Option<Expr>, Error> {
    power_content::from_factors(ctx, factors)
}

/// For finite scalars, raising to a positive rational power at most one
/// does not wind the principal argument across its branch cut. Subsequent
/// positive rational powers can be composed, including at zero.
pub fn principal_power_composition(
    ctx: &Ctx<'_>,
    base: Expr,
    a: Expr,
    b: Expr,
) -> Result<bool, Error> {
    use verin_kernel::Rational;
    Ok(
        matches!(ctx.view(a)?, NodeView::Rational(q) if q.signum() > 0 && *q <= Rational::ONE)
            && matches!(ctx.view(b)?, NodeView::Rational(q) if q.signum() > 0)
            && ctx.facts(base)?.is_finite_scalar(),
    )
}
/// Internal simplifier bridge: only return a quadratic quotient if an exact
/// check of both its value and original domain accepts it after cancellation.
#[doc(hidden)]
pub fn quadratic_quotient_candidates(
    ctx: &Ctx<'_>,
    input: Expr,
    mut cancel: impl FnMut(Expr) -> Result<Expr, Error>,
) -> Result<Vec<Expr>, Error> {
    use polynomial::quadratic_quotient::{guard, identity, propose};
    let mut verified = Vec::new();
    for conjugate in [false, true] {
        let Some(raw) = propose(ctx, input, conjugate)? else {
            continue;
        };
        let cancelled = match cancel(raw) {
            Ok(value) => value,
            Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => {
                continue;
            }
            Err(error) => return Err(error),
        };
        // Cancellation's guards refer to its intermediate (possibly
        // conjugated) input. Check the value on the actual source domain.
        let value = match ctx.view(cancelled)? {
            NodeView::Guarded { value, .. } => value,
            _ => cancelled,
        };
        if let Some(candidate) = guard(ctx, input, value)?
            && !verified.contains(&candidate)
            && identity(ctx, input, candidate)?
        {
            verified.push(candidate);
        }
    }
    Ok(verified)
}

/// Internal proposal for cancelling sums with logarithmic phase shifts.
#[doc(hidden)]
pub fn exponential_residual_candidate(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Expr>, Error> {
    polynomial::exponential_residual::candidate(ctx, input)
}

/// Exact equality of bounded expressions with trigonometric and exponential
/// terms, including both sides' domains. Declines outside the Euler reader.
pub fn exact_wave_identity(ctx: &Ctx<'_>, expression: Expr, result: Expr) -> Result<bool, Error> {
    polynomial::euler::zero_identity(ctx, expression, result)
}

/// The registered body is the meaning of this elementary call. An
/// identical body can be checked without polynomial conversion or sampling.
fn direct_elementary_definition(
    ctx: &Ctx<'_>,
    expression: Expr,
    result: Expr,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [arg],
    } = ctx.view(expression)?
    else {
        return Ok(false);
    };
    // Only registered elementary heads have a definition property.
    if function <= BuiltinFunction::Magnitude.id() {
        return Ok(false);
    }
    let Some(verin_kernel::PropertyValue::Native(define)) = ctx
        .registry()
        .property_key("elementary_definition")
        .and_then(|key| ctx.property(function, key))
    else {
        return Ok(false);
    };
    if !ctx.facts(*arg)?.is_finite_scalar() {
        return Ok(false);
    }
    match define(ctx, &[Value::Expr(*arg)]) {
        Ok(value) => Ok(value == Value::Expr(result)),
        Err(error) if matches!(error.kind, verin_kernel::ErrorKind::Undefined { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}

/// `assume(expression, condition) = result`: equal where `expression` is
/// defined and `condition` holds, and undefined where `condition` fails.
fn check_assume(ctx: &Ctx<'_>, inputs: &[Value], output: &Value) -> Result<EvidenceLevel, Error> {
    let [Value::Expr(expression), Value::Expr(condition), tail @ ..] = inputs else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if !matches!(tail, [] | [Value::Bool(_)]) {
        return Ok(EvidenceLevel::Unsupported);
    };
    let Value::Expr(result) = output else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let roots = [*expression, *condition, *result];
    let outcome = check_property(
        ctx,
        &roots,
        Request::Assume(*condition, *expression, *result),
    )?;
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
/// sides differ refutes a rule, not Verin: the level is then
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
        return Ok(EvidenceLevel::VerinProved);
    }
    let roots = [*expression, *result];
    let outcome = check_property(
        ctx,
        &roots,
        Request::Equation(&[], None, *expression, *result),
    )?;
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
    // `a = a` holds wherever `a` is defined; an `a` defined nowhere
    // (`1/c` for an unexpanded zero `c`) would make it vacuous, so a
    // defined value at some point is required (R6 in
    // docs/design/checker-extraction.md). Otherwise it is sampled.
    if left == right && defined_somewhere(ctx, left)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    let roots = [claim];
    let outcome = check_property(ctx, &roots, Request::Equation(guards, given, left, right))?;
    finish(ctx, outcome, &roots, || Ok(claim), "a certificate's claim")
}

/// Whether `e` has a value at some sample point (exact, or a box).
fn defined_somewhere(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    sampling::at_some_point(ctx, &[e], |evaluator| Ok(evaluator.value(e)?.is_value()))
}

/// Checks one construction step: `function(arguments) = output` wherever
/// the input is defined and the step's conditions hold.
pub fn check_step(ctx: &Ctx<'_>, step: &ConstructionStep) -> Result<EvidenceLevel, Error> {
    let conditions = step_conditions(ctx, step)?;
    if polynomial::euler::step(ctx, step.function, &step.arguments, step.output)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    let mut roots = step.arguments.clone();
    roots.push(step.output);
    roots.extend_from_slice(&conditions);
    let outcome = check_property(ctx, &roots, Request::Step(&conditions, step))?;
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
                kind: verin_kernel::ErrorKind::ClaimRefuted { .. },
                ..
            }) => return Ok(Some(index)),
            Err(error) => return Err(error),
        }
    }
    Ok(None)
}

/// Whether `certificate.claim` is the statement its payload proves (see
/// `claim_is_bound`); `false` for an unregistered kind. Lean replay asks
/// the same before stating a theorem from the payload.
pub(crate) fn claim_bound(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<bool, Error> {
    match ctx.registry().certificate_kind_descriptor(certificate.kind) {
        Some(descriptor) => claim_is_bound(ctx, descriptor.name.as_str(), certificate),
        None => Ok(false),
    }
}

/// Whether `certificate.claim` is the statement its payload proves, as the
/// producers state it: by default the tuple of the payload, otherwise the
/// kind's own selection of payload items. A payload checker checks only
/// the payload, so an unbound claim (`1 = 2` with a valid payload) must not
/// inherit its level (B9 in docs/design/checker-extraction.md). The series
/// and obstruction checkers compare the claim themselves.
fn claim_is_bound(ctx: &Ctx<'_>, kind: &str, certificate: &Certificate) -> Result<bool, Error> {
    if [
        derivatives::series::SERIES_EXPANSION,
        derivatives::obstruction::KIND,
        polynomial::groebner::IDEAL_MEMBERSHIP,
        polynomial::groebner::ZERO_DIMENSIONAL,
    ]
    .contains(&kind)
    {
        return Ok(true);
    }
    let p = certificate.payload.as_slice();
    if kind == derivatives::ANTIDERIVATIVE {
        return Ok(matches!(p.len(), 3 | 4)
            && ctx.claim_call(BuiltinFunction::Tuple, &p[..3])? == certificate.claim);
    }
    let NodeView::Call {
        function,
        arguments: claimed,
    } = ctx.view(certificate.claim)?
    else {
        return Ok(false);
    };
    if kind == "cancellation" {
        return Ok(function == BuiltinFunction::Equal.id() && claimed == p);
    }
    if function == BuiltinFunction::Equal.id() {
        return Ok(matches!(kind, "expansion" | "factorization") && claimed == p);
    }
    if function != BuiltinFunction::Tuple.id() {
        return Ok(false);
    }
    if claimed == p {
        return Ok(true);
    }
    let selected: Vec<Expr> = match (kind, p) {
        ("gcd_cofactors", [a, b, g, ..]) => vec![*a, *b, *g],
        ("pseudo_division", [a, b, variable, remainder, _]) => {
            vec![*a, *b, *variable, *remainder]
        }
        ("subresultant_sequence", [a, b, variable, elements @ ..]) => {
            let [.., last] = claimed else {
                return Ok(false);
            };
            let NodeView::Call {
                function,
                arguments: listed,
            } = ctx.view(*last)?
            else {
                return Ok(false);
            };
            if function != BuiltinFunction::Tuple.id() || listed != elements {
                return Ok(false);
            }
            vec![*a, *b, *variable, *last]
        }
        ("groebner_basis", [polynomials, variables, _, _, basis, ..]) => {
            vec![*polynomials, *variables, *basis]
        }
        ("polynomial_reduction", [e, polynomials, variables, _, _, output, ..]) => {
            vec![*e, *polynomials, *variables, *output]
        }
        _ => return Ok(false),
    };
    Ok(claimed == selected.as_slice())
}

/// Checks a certificate: its kind must be one this crate checks, every
/// cited theorem must exist in Verin's Lean library (otherwise `Failed`),
/// every step must hold, and the level is the claim's.
///
/// `expansion` and `factorization` payloads are `[input, result]`, checked
/// as an identity with equal domains; `gcd_cofactors` payloads are
/// `[a, b, g, a / g, b / g]`, optionally with Bézout coefficients `[s, t]`.
/// The other algebra kinds' payloads are listed with their names in
/// `certificate`.
pub fn check_certificate(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<EvidenceLevel, Error> {
    let Some(descriptor) = ctx.registry().certificate_kind_descriptor(certificate.kind) else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let name = descriptor.name.as_str();
    if name != REWRITE_CHAIN {
        let checker = ALL
            .iter()
            .flat_map(|checks| checks.certificates)
            .find(|&&(kind, _)| kind == name);
        return match checker {
            Some(&(_, Some(check))) => {
                // A refuted payload is reported as such; a verified one
                // lends its level only to the claim it proves.
                let level = check(ctx, certificate)?;
                if level != EvidenceLevel::Failed && !claim_is_bound(ctx, name, certificate)? {
                    return Ok(EvidenceLevel::Unsupported);
                }
                Ok(level)
            }
            _ => Ok(EvidenceLevel::Unsupported),
        };
    }
    // A pinned external citation is provenance, not evidence: the same
    // step and claim checks below still apply. Lean replay is separate.
    if !certificate.cites.iter().all(|theorem| {
        is_known_theorem(&theorem.0) || verin_osr::data::is_simplify_theorem(&theorem.0)
    }) {
        return Ok(EvidenceLevel::Failed);
    }
    let mut exact_steps = true;
    for step in rewrite_chain_steps(ctx, certificate)? {
        exact_steps &= check_step(ctx, &step)? == EvidenceLevel::VerinProved;
    }
    let (header, _) = crate::certificate::chain_payload(ctx, certificate)?;
    let (given, equation) = match ctx.view(certificate.claim)? {
        NodeView::Call {
            function,
            arguments: &[given, body],
        } if function == BuiltinFunction::Implies.id() => (Some(given), body),
        _ => (None, certificate.claim),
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
    let [left, right] = header.unwrap_or([left, right]);
    if left == right && defined_somewhere(ctx, left)? {
        return Ok(EvidenceLevel::VerinProved);
    }
    if polynomial::exponential_residual::identity(ctx, left, right)?
        || polynomial::exact_identity(ctx, left, right)?
        || (exact_steps && polynomial::euler::identity(ctx, left, right)?)
        || algebraic_zero_identity(ctx, left, right)?
        || polynomial::radical_zero::identity(ctx, left, right)?
        || radicals::real_rational_square(ctx, left, right)?
        || polynomial::positive_power_shift::identity(ctx, left, right)?
        || polynomial::integer_period::constant_identity(ctx, left, right)?
        || piecewise::same_order_identity(ctx, left, right)?
        || piecewise::scalar_lift_identity(ctx, left, right, MAX_BRANCH_DEPTH)?
    {
        return Ok(EvidenceLevel::VerinProved);
    }
    // Check both directions: a result must neither lose nor acquire domain.
    // The same premises are used in each direction, never the result's guards.
    let roots = [certificate.claim];
    let mut level = EvidenceLevel::VerinProved;
    for (a, b) in [(left, right), (right, left)] {
        let outcome = check_property(ctx, &roots, Request::Equation(&[], given, a, b))?;
        level = level.max(finish(
            ctx,
            outcome,
            &roots,
            || Ok(certificate.claim),
            "a certificate's identity",
        )?);
    }
    Ok(level)
}
