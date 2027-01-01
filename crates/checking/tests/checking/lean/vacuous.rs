//! Claims whose theorem holds because its premises never do. Lean accepts
//! them, and they say nothing about a value.

use super::*;
use BuiltinFunction as B;

/// The level if Lean accepts the theorem for `claim`, and why it is not
/// `LeanCertified`.
fn raised(ctx: &Ctx<'_>, claim: Expr) -> Result<(bool, String), Error> {
    let certificate = rewrite_chain(ctx, claim, &[])?;
    let result = raised_by_acceptance(ctx, &[certificate])?;
    Ok((
        result.levels[0] == EvidenceLevel::LeanCertified,
        result.reasons[0].clone().unwrap_or_default(),
    ))
}

fn assert_withheld(ctx: &Ctx<'_>, claim: Expr) -> Result<(), Error> {
    let (certified, why) = raised(ctx, claim)?;
    assert!(!certified && why.contains("no point was found"), "{why}");
    Ok(())
}

fn assert_raised(ctx: &Ctx<'_>, claim: Expr) -> Result<(), Error> {
    let (certified, why) = raised(ctx, claim)?;
    assert!(certified, "{why}");
    Ok(())
}

/// `(L ↔ R) ∧ (L → l = r)` holds for any `l` and `r` if `L` and `R` are
/// false.
#[test]
fn two_sides_defined_nowhere_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two, x) = (int(ctx, 1), int(ctx, 2), symbol(ctx, "x"));
        let at = |value| relation(ctx, B::Equal, x, int(ctx, value));
        // 1 = 2 where x is 0 and 1.
        let never = [at(0), at(1)];
        let claim = ctx.claim_call(
            B::Equal,
            &[ctx.guarded(one, &never)?, ctx.guarded(two, &never)?],
        )?;
        assert_withheld(ctx, claim)?;
        Ok(())
    });
}

/// `(1 + y)/c = 1/c + y/c`.
fn distributed_quotient(ctx: &Ctx<'_>, denominator: Expr) -> Result<Expr, Error> {
    let (one, y) = (int(ctx, 1), symbol(ctx, "y"));
    let inverse = ctx.power(denominator, int(ctx, -1))?;
    ctx.claim_call(
        B::Equal,
        &[
            ctx.multiply(inverse, ctx.add(one, y)?)?,
            ctx.add(inverse, ctx.multiply(inverse, y)?)?,
        ],
    )
}

/// `product - expanded` is a zero divisor that does not look it.
fn hidden_zero_divisor(ctx: &Ctx<'_>, product: Expr, expanded: Expr) -> Result<(), Error> {
    let zero = ctx.add(product, ctx.multiply(int(ctx, -1), expanded)?)?;
    assert_ne!(zero, int(ctx, 0));
    assert_withheld(ctx, distributed_quotient(ctx, zero)?)
}

#[test]
fn two_sides_with_a_hidden_zero_divisor_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two, x) = (int(ctx, 1), int(ctx, 2), symbol(ctx, "x"));
        let product = ctx.multiply(x, ctx.add(x, one)?)?;
        hidden_zero_divisor(ctx, product, ctx.add(ctx.power(x, two)?, x)?)
    });
}

/// The square of `1 + x` without its own expansion.
#[test]
#[ignore = "slow: expands a square"]
fn two_sides_with_a_hidden_square_as_zero_divisor_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two, x) = (int(ctx, 1), int(ctx, 2), symbol(ctx, "x"));
        let square = ctx.power(ctx.add(one, x)?, two)?;
        let expanded = ctx.add(ctx.add(ctx.power(x, two)?, ctx.multiply(two, x)?)?, one)?;
        hidden_zero_divisor(ctx, square, expanded)
    });
}

#[test]
fn two_sides_with_a_nonzero_divisor_are_certified() {
    with_ctx(|ctx| assert_raised(ctx, distributed_quotient(ctx, symbol(ctx, "x"))?));
}

/// Premises that exclude each other, or a declared domain.
#[test]
fn contradictory_premises_are_not_certified() {
    with_ctx(|ctx| {
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        let (x, p) = (symbol(ctx, "x"), member(ctx, "p", "PositiveReals"));
        let at = |e, value| ctx.claim_call(B::Equal, &[e, int(ctx, value)]);
        let never = ctx.claim_call(B::And, &[at(x, 0)?, at(x, 1)?])?;
        let false_equation = ctx.claim_call(B::Equal, &[one, two])?;
        for premise in [never, at(p, -1)?] {
            assert_withheld(ctx, ctx.claim_call(B::Implies, &[premise, false_equation])?)?;
        }
        // One point of the plane, which no random point meets.
        let claim = ctx.claim_call(B::Equal, &[ctx.power(x, two)?, int(ctx, 9)])?;
        assert_raised(ctx, ctx.claim_call(B::Implies, &[at(x, 3)?, claim])?)?;
        Ok(())
    });
}

/// A certificate of `kind` whose claim is its payload, and the level as in
/// [`raised`].
fn raised_kind(ctx: &Ctx<'_>, kind: &str, payload: Vec<Expr>) -> Result<(bool, String), Error> {
    let certificate = Certificate {
        kind: ctx.registry().certificate_kind(kind).unwrap(),
        claim: ctx.claim_call(B::Tuple, &payload)?,
        payload,
        cites: Vec::new(),
    };
    let result = raised_by_acceptance(ctx, &[certificate])?;
    Ok((
        result.levels[0] == EvidenceLevel::LeanCertified,
        result.reasons[0].clone().unwrap_or_default(),
    ))
}

/// The limit of `1/x` at `-∞` is 0, but a positive `x` doesn't go there.
#[test]
fn a_limit_outside_the_declared_domain_is_not_certified() {
    with_ctx(|ctx| {
        let down = ctx.construct_builtin(B::NegativeInfinity, &[])?;
        let (zero, one) = (int(ctx, 0), int(ctx, 1));
        for (name, domain, expected) in [
            ("r", "Reals", true),
            ("n", "NegativeReals", true),
            ("p", "PositiveReals", false),
            ("k", "Naturals", false),
        ] {
            let x = member(ctx, name, domain);
            let f = ctx.power(x, int(ctx, -1))?;
            let (certified, why) = raised_kind(ctx, "limit", vec![f, x, down, zero, zero])?;
            assert_eq!(certified, expected, "{domain}: {why}");
        }
        // At zero from the left, and from the right.
        let p = member(ctx, "p", "PositiveReals");
        let f = ctx.construct_builtin(B::Exp, &[p])?;
        for (side, expected) in [(-1, false), (1, true)] {
            let payload = vec![f, p, zero, int(ctx, side), one];
            let (certified, why) = raised_kind(ctx, "limit", payload)?;
            assert_eq!(certified, expected, "{side}: {why}");
        }
        Ok(())
    });
}

/// An expansion at -1 says nothing about a positive variable.
#[test]
fn a_series_outside_the_declared_domain_is_not_certified() {
    use verin_api::{CalculusOperations, SeriesExpansionOptions};
    with_ctx(|ctx| {
        for (name, domain, expected) in [("r", "Reals", true), ("p", "PositiveReals", false)] {
            let x = member(ctx, name, domain);
            let f = ctx.construct_builtin(B::Exp, &[ctx.add(x, int(ctx, 1))?])?;
            let (result, recording) = record(ctx, |ctx| {
                ctx.series_expansion(
                    f,
                    x,
                    SeriesExpansionOptions {
                        at: Some(int(ctx, -1)),
                        up_to: Some(int(ctx, 2)),
                        ..Default::default()
                    },
                )
            });
            result?;
            let kind = ctx.registry().certificate_kind("series_expansion");
            let certificate = recording
                .steps()
                .into_iter()
                .find_map(|step| match step {
                    verin_checking::RecordedStep::Operation(step) => {
                        step.certificate.filter(|c| Some(c.kind) == kind)
                    }
                    _ => None,
                })
                .unwrap();
            let raised = raised_by_acceptance(ctx, &[certificate])?;
            assert_eq!(
                raised.levels[0] == EvidenceLevel::LeanCertified,
                expected,
                "{domain}: {:?}",
                raised.reasons
            );
        }
        Ok(())
    });
}

/// `x = 5` has no negative solution, and none between 0 and 1. Of an
/// interval the statement in Lean says only that `x` is real, so it proves
/// nothing about the members of one, also where the solution is inside.
#[test]
fn a_solution_outside_the_declared_domain_is_not_certified() {
    with_ctx(|ctx| {
        let call = |head: &str, arguments: &[Expr]| {
            ctx.construct(ctx.registry().function(head).unwrap(), arguments)
        };
        let closed = ctx.construct_builtin(B::False, &[])?;
        let interval = |end| call("Interval", &[int(ctx, 0), int(ctx, end), closed, closed]);
        for (name, domain, expected) in [
            ("real", call("Reals", &[])?, true),
            ("positive", call("PositiveReals", &[])?, true),
            ("negative", call("NegativeReals", &[])?, false),
            ("narrow", interval(1)?, false),
            ("wide", interval(9)?, false),
        ] {
            let options = SymbolOptions {
                domain: Some(domain),
                ..SymbolOptions::default()
            };
            let x = ctx.symbol(name, options)?;
            let equation = ctx.add(x, int(ctx, -5))?;
            let unknowns = ctx.claim_call(B::Tuple, &[x])?;
            let header = ctx.claim_call(B::Tuple, &[equation])?;
            let members = call("FiniteSet", &[int(ctx, 5)])?;
            let result = call("solution", &[header, unknowns, members])?;
            let (certified, why) =
                raised_kind(ctx, "solution_set", vec![equation, unknowns, result])?;
            assert_eq!(certified, expected, "{name}: {why}");
        }
        Ok(())
    });
}

/// `∫ 1 dx = x` where no neighborhood satisfies the guards.
#[test]
fn an_antiderivative_without_a_neighborhood_is_not_certified() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let a = member(ctx, "a", "Reals");
        let (zero, one, two) = (int(ctx, 0), int(ctx, 1), int(ctx, 2));
        let trace = ctx.claim_call(B::Tuple, &[])?;
        let when = |head, value| relation(ctx, head, x, value);
        for (guards, expected) in [
            (vec![when(B::Greater, one), when(B::Less, zero)], false),
            (vec![when(B::Equal, two)], false),
            (
                vec![when(B::GreaterOrEqual, zero), when(B::LessOrEqual, zero)],
                false,
            ),
            (vec![when(B::Greater, one)], true),
            (vec![relation(ctx, B::Equal, a, two)], true),
        ] {
            let payload = vec![
                ctx.guarded(one, &guards)?,
                x,
                ctx.guarded(x, &guards)?,
                trace,
            ];
            let (certified, why) = raised_antiderivative(ctx, payload)?;
            assert_eq!(certified, expected, "{guards:?}: {why}");
        }
        Ok(())
    });
}

/// `∫ 1/c dx = x/c` where `c` is a zero that does not look it.
#[test]
fn an_antiderivative_with_a_hidden_zero_divisor_is_not_certified() {
    with_ctx(|ctx| {
        let x = member(ctx, "x", "Reals");
        let a = member(ctx, "a", "Reals");
        let (one, two) = (int(ctx, 1), int(ctx, 2));
        let trace = ctx.claim_call(B::Tuple, &[])?;
        // 1/c for c = (1 + a)² - a² - 2a - 1.
        let square = ctx.power(ctx.add(one, a)?, two)?;
        let expanded = ctx.add(ctx.add(ctx.power(a, two)?, ctx.multiply(two, a)?)?, one)?;
        let hidden = ctx.add(square, ctx.multiply(int(ctx, -1), expanded)?)?;
        for (denominator, expected) in [(hidden, false), (a, true)] {
            let f = ctx.power(denominator, int(ctx, -1))?;
            let payload = vec![f, x, ctx.multiply(f, x)?, trace];
            let (certified, why) = raised_antiderivative(ctx, payload)?;
            assert_eq!(certified, expected, "{why}");
        }
        Ok(())
    });
}

/// As [`raised_kind`]; the claim leaves out the trace.
fn raised_antiderivative(ctx: &Ctx<'_>, payload: Vec<Expr>) -> Result<(bool, String), Error> {
    let certificate = Certificate {
        kind: ctx.registry().certificate_kind("antiderivative").unwrap(),
        claim: ctx.claim_call(B::Tuple, &payload[..3])?,
        payload,
        cites: Vec::new(),
    };
    let result = raised_by_acceptance(ctx, &[certificate])?;
    Ok((
        result.levels[0] == EvidenceLevel::LeanCertified,
        result.reasons[0].clone().unwrap_or_default(),
    ))
}
