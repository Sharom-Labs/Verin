//! Every kind of certificate that a checker reads, each with a false claim:
//! in the table of its operation in `hostile`, or here, for a kind that
//! no operation's checker covers. A new kind must be added to [`KINDS`].

use std::collections::BTreeSet;

use verin_api::{CalculusOperations, SumOptions};
use verin_checking::{
    RecordedStep, check_certificate, checked_certificate_kinds, checked_operations, record,
    rewrite_chain,
};
use verin_kernel::*;

use super::{add, call, not_proved, power, times, tuple};
use crate::support::*;

/// Where the false claims of a kind are.
enum Claims {
    /// With those of this operation.
    Of(&'static str),
    /// Here: the kind has no operation of its own.
    Here(fn(&Ctx<'_>) -> Result<Certificate, Error>),
}

use Claims::{Here, Of};

const KINDS: &[(&str, Claims)] = &[
    ("rewrite_chain", Here(false_chain)),
    ("gosper_sum", Here(false_gosper)),
    ("wz_sum", Here(false_wz)),
    ("creative_telescoping", Here(false_creative)),
    ("not_elementary", Here(false_obstruction)),
    ("derivative", Of("derivative")),
    ("jacobian", Of("jacobian")),
    ("antiderivative", Of("integrate")),
    ("series_expansion", Of("series_expansion")),
    ("lifted_definitions", Of("lift_repeated")),
    ("limit", Of("limit")),
    ("adjugate", Of("adjugate")),
    ("characteristic_polynomial", Of("characteristic_polynomial")),
    ("cofactor", Of("cofactor")),
    ("cofactor_matrix", Of("cofactor_matrix")),
    ("column_space", Of("column_space")),
    ("determinant", Of("determinant")),
    ("echelon_form", Of("echelon_form")),
    ("inverse", Of("inverse")),
    ("is_nilpotent", Of("is_nilpotent")),
    ("kernel_vectors", Of("null_space")),
    ("linear_solution", Of("linear_solve")),
    ("matrix_power", Of("matrix_power")),
    ("row_reduction", Of("row_reduce")),
    ("row_space", Of("row_space")),
    ("discriminant", Of("discriminant")),
    ("expansion", Of("expand")),
    ("cancellation", Of("cancel")),
    ("factorization", Of("factor")),
    ("gcd_cofactors", Of("gcd")),
    ("pseudo_division", Of("pseudo_remainder")),
    ("resultant", Of("resultant")),
    ("subresultant_sequence", Of("subresultants")),
    ("degree", Of("degree")),
    ("groebner_basis", Of("groebner_basis")),
    ("ideal_membership", Of("is_in_ideal")),
    ("zero_dimensional", Of("is_zero_dimensional")),
    ("polynomial_reduction", Of("reduce")),
    ("root_isolation", Of("all_roots")),
    ("algebraic_value", Of("minimal_polynomial")),
    ("solution_set", Of("solve")),
];

/// `x = x + 1`, from the true step `x^1 = x`.
fn false_chain(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let (x, one) = (symbol(ctx, "x"), int(ctx, 1));
    let step = ConstructionStep {
        function: BuiltinFunction::Power.id(),
        arguments: vec![x, one],
        output: x,
        conditions: Vec::new(),
        assumed: Vec::new(),
        theorems: vec![theorem("Verin.Rules.exponentOne")],
    };
    let claim = ctx.claim_call(BuiltinFunction::Equal, &[x, ctx.add(x, one)?])?;
    rewrite_chain(ctx, claim, &[step])
}

/// The certificate recorded for the sum of `term` over `k` from 0 to `n`.
fn sum_certificate(ctx: &Ctx<'_>, kind: &str, term: Expr, n: Expr) -> Result<Certificate, Error> {
    let bounds = (int(ctx, 0), n);
    let (sum, recording) = record(ctx, |ctx| {
        // The sum waits to be asked for its value.
        ctx.force(ctx.sum(term, symbol(ctx, "k"), bounds, SumOptions::default())?)
    });
    sum?;
    let wanted = ctx.registry().certificate_kind(kind);
    let certificate = recording.steps().into_iter().find_map(|step| match step {
        RecordedStep::Operation(step) => step.certificate.filter(|c| Some(c.kind) == wanted),
        RecordedStep::Construction(_) => None,
    });
    Ok(certificate.unwrap_or_else(|| panic!("no {kind} certificate")))
}

/// The same with a value that is one too large. The honest one must pass
/// the replay, or the false one would show nothing.
fn false_sum(ctx: &Ctx<'_>, kind: &str, term: Expr, n: Expr) -> Result<Certificate, Error> {
    let mut certificate = sum_certificate(ctx, kind, term, n)?;
    assert_eq!(
        check_certificate(ctx, &certificate)?,
        EvidenceLevel::Inconclusive,
        "the recorded {kind} certificate"
    );
    let value = certificate.payload.last_mut().expect("a value");
    *value = ctx.add(*value, int(ctx, 1))?;
    certificate.claim = ctx.claim_call(BuiltinFunction::Tuple, &certificate.payload)?;
    Ok(certificate)
}

fn factorial(ctx: &Ctx<'_>, of: Expr) -> Expr {
    call(ctx, "factorial", &[of])
}

/// `n!/(k! (n - k)!)`.
fn binomial(ctx: &Ctx<'_>, n: Expr) -> Expr {
    let k = symbol(ctx, "k");
    let rest = add(ctx, &[n, times(ctx, int(ctx, -1), k)]);
    let below = times(
        ctx,
        power(ctx, factorial(ctx, k), -1),
        power(ctx, factorial(ctx, rest), -1),
    );
    times(ctx, factorial(ctx, n), below)
}

/// The sum of `k k!` is `(n + 1)! - 1`.
fn false_gosper(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let (k, n) = (symbol(ctx, "k"), member(ctx, "n", "Naturals"));
    false_sum(ctx, "gosper_sum", times(ctx, k, factorial(ctx, k)), n)
}

/// The sum of the squared binomial coefficients is `(2n)!/n!^2`.
fn false_wz(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let n = member(ctx, "n", "Naturals");
    false_sum(ctx, "wz_sum", power(ctx, binomial(ctx, n), 2), n)
}

/// The sum of the binomial coefficients is `2^n`.
fn false_creative(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let n = member(ctx, "n", "Naturals");
    false_sum(ctx, "creative_telescoping", binomial(ctx, n), n)
}

/// `2x exp(x^2)`, the derivative of `exp(x^2)`, as not elementary.
fn false_obstruction(ctx: &Ctx<'_>) -> Result<Certificate, Error> {
    let x = symbol(ctx, "x");
    let [zero, one, two] = [0, 1, 2].map(|value| int(ctx, value));
    let t = ctx.construct_builtin(BuiltinFunction::Exp, &[power(ctx, x, 2)])?;
    let f = times(ctx, times(ctx, two, x), t);
    let integral = call(ctx, "integral", &[f, x]);
    Ok(Certificate {
        kind: ctx.registry().certificate_kind("not_elementary").unwrap(),
        claim: tuple(ctx, &[f, x, integral]),
        // t = exp(x^2/1), f = (2x/1) t, and the witness 1, which leaves no
        // remainder: it is the antiderivative's coefficient.
        payload: vec![
            f,
            x,
            t,
            tuple(ctx, &[zero, zero, one]),
            tuple(ctx, &[one]),
            tuple(ctx, &[zero, two]),
            tuple(ctx, &[one]),
            tuple(ctx, &[one]),
        ],
        cites: Vec::new(),
    })
}

/// Whether the false certificate of `name` is kept from a proof.
fn is_not_proved(name: &str) {
    let (_, claims) = KINDS.iter().find(|(kind, _)| *kind == name).unwrap();
    with_ctx(|ctx| {
        let Here(state) = claims else {
            panic!("the claims of {name} are elsewhere")
        };
        let certificate = state(ctx)?;
        assert_eq!(
            Some(certificate.kind),
            ctx.registry().certificate_kind(name)
        );
        let level = check_certificate(ctx, &certificate);
        assert!(not_proved(level), "a false {name} certificate is proved");
        Ok(())
    });
}

#[test]
fn a_chain_of_true_steps_does_not_prove_another_claim() {
    is_not_proved("rewrite_chain");
}

#[test]
fn a_false_telescoped_sum_is_not_proved() {
    is_not_proved("gosper_sum");
}

#[test]
fn a_false_convolution_is_not_proved() {
    is_not_proved("wz_sum");
}

#[test]
fn a_false_value_of_a_recurrence_is_not_proved() {
    is_not_proved("creative_telescoping");
}

#[test]
fn an_elementary_integral_is_not_proved_to_be_none() {
    is_not_proved("not_elementary");
}

#[test]
fn every_certificate_kind_has_false_claims() {
    let _guard = verin_test_support::start();
    let listed: BTreeSet<&str> = KINDS.iter().map(|&(kind, _)| kind).collect();
    assert_eq!(listed.len(), KINDS.len(), "a kind is listed twice");
    let read: BTreeSet<&str> = checked_certificate_kinds().collect();
    assert_eq!(listed, read);
    let operations: BTreeSet<&str> = checked_operations().collect();
    let mut here = BTreeSet::new();
    for (kind, claims) in KINDS {
        match claims {
            Of(operation) => assert!(operations.contains(operation), "{kind}: {operation}"),
            Here(_) => {
                here.insert(*kind);
            }
        }
    }
    // Each of these has its own test above.
    let tested = BTreeSet::from([
        "creative_telescoping",
        "gosper_sum",
        "not_elementary",
        "rewrite_chain",
        "wz_sum",
    ]);
    assert_eq!(here, tested);
}
