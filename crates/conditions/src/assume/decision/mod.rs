//! A uniform answer holds throughout the defined domain, which may be
//! empty. Only a checked point can prove existence (or refute universality).
mod affine;
mod bounds;
mod order;
mod ranges;
mod witness;
use super::{check_condition, conjuncts, implied_facts, strip};
pub(super) fn incompatible(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<bool, Error> {
    let Some(bounds) = bounds::collect(ctx, parts)? else {
        return Ok(true);
    };
    if order::incompatible(ctx, parts)? {
        return Ok(true);
    }
    for &part in parts {
        if ranges::decide(ctx, part, &bounds)? == Truth::False {
            return Ok(true);
        }
    }
    Ok(false)
}
use verin_core_functions::decide;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, EvidenceLevel, Expr, NodeView, RegistrationError,
    RegistryBuilder, Truth, Value,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder
        .operation_with_structural_query("always", |ctx, args| query(ctx, args, Query::Always))?;
    builder.operation("sometimes", |ctx, args| query(ctx, args, Query::Sometimes))?;
    builder.operation("allows", |ctx, args| query(ctx, args, Query::Allows))
}

#[derive(Clone, Copy)]
enum Query {
    Always,
    Sometimes,
    Allows,
}

/// The reason distinguishes evidence of absence from absence of evidence.
/// No predicate checker is registered. Do not treat the engine's own exact
/// evaluation as an independent certificate, even at a concrete point.
enum Reason {
    Excluded,
    Witness,
    Undecided,
}

impl Query {
    fn answer(self, ctx: &Ctx<'_>, reason: Reason) -> Result<Value, Error> {
        let universal = matches!(self, Self::Always);
        let (truth, evidence, why) = match reason {
            Reason::Excluded => (
                if universal { Truth::True } else { Truth::False },
                EvidenceLevel::Unsupported,
                "domain facts or a contradiction exclude the opposite answer",
            ),
            Reason::Witness => (
                if universal { Truth::False } else { Truth::True },
                EvidenceLevel::Unsupported,
                "an exact point satisfies the domain and guards",
            ),
            Reason::Undecided => (
                Truth::Unknown,
                EvidenceLevel::Inconclusive,
                "neither a uniform fact nor an exact point decided the question",
            ),
        };
        if ctx
            .settings()
            .minimum_evidence
            .is_some_and(|minimum| evidence > minimum)
        {
            return Err(Error::new(
                ErrorKind::InsufficientEvidence,
                format!(
                    "{truth:?}: {why}; predicate evidence is {evidence:?} (no independent checker)"
                ),
            ));
        }
        Ok(Value::Truth(truth))
    }
}

fn query(ctx: &Ctx<'_>, args: &[Value], query: Query) -> Result<Value, Error> {
    let mut guards = Vec::new();
    let mut target = None;
    let input = match (query, args) {
        (Query::Always | Query::Sometimes, [Value::Expr(c)]) => *c,
        (Query::Allows, [Value::Expr(e), Value::Expr(c)]) => {
            let value = ctx.force(*e)?;
            // Rebuilding also detects partial expressions such as x^-1
            // restricted to x = 0. Failure to refute is not a witness.
            match super::assume(ctx, value, ctx.force(*c)?, false) {
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) => return query.answer(ctx, Reason::Excluded),
                Err(error) => return Err(error),
                Ok(_) => {}
            }
            target = Some(strip(ctx, value, &mut guards)?);
            *c
        }
        _ => {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "condition".into(),
                },
                "expected a condition such as x.equal_to(0), not a boolean",
            ));
        }
    };
    let c = strip(ctx, ctx.force(input)?, &mut guards)?;
    // Test equality to zero on the compact form. The condition itself
    // keeps the original operands for printing and structural comparisons.
    let c = if let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(c)?
        && [
            F::Equal,
            F::NotEqual,
            F::Less,
            F::LessOrEqual,
            F::Greater,
            F::GreaterOrEqual,
        ]
        .iter()
        .any(|f| function == f.id())
        && (matches!(ctx.view(*a)?, NodeView::Pending(_))
            || matches!(ctx.view(*b)?, NodeView::Pending(_)))
    {
        if let Some(f) = ctx.registry().function("matrix")
            && let Some(key) = ctx.registry().property_key("determinant_comparison")
            && let Some(verin_kernel::PropertyValue::Native(hook)) = ctx.property(f, key)
            && let Value::Expr(answer) = hook(ctx, &[Value::Expr(c)])?
        {
            answer
        } else {
            let mut sides = [*a, *b];
            for i in 0..2 {
                if matches!(ctx.view(sides[i])?, NodeView::Pending(_)) {
                    sides[i] = match verin_algebra::compact(ctx, sides[i])? {
                        Some(e)
                            if function == F::Equal.id()
                                && matches!(ctx.view(sides[1-i])?,NodeView::Integer(n) if n.is_zero()) =>
                        {
                            let e = strip(ctx, e, &mut guards)?;
                            if verin_algebra::compact_zero(ctx, e)? {
                                sides[1 - i]
                            } else {
                                e
                            }
                        }
                        _ => ctx.force(sides[i])?,
                    };
                }
            }
            if sides != [*a, *b] {
                strip(ctx, ctx.construct(function, &sides)?, &mut guards)?
            } else {
                c
            }
        }
    } else {
        c
    };
    let c = verin_algebra::ring_equality(ctx, c)?;
    check_condition(ctx, c)?;
    let wanted = if matches!(query, Query::Always) {
        Truth::False
    } else {
        Truth::True
    };
    let reason = if excludes(ctx, c, &guards, wanted)? {
        Reason::Excluded
    } else if witness::find(ctx, c, &guards, target, wanted)? {
        Reason::Witness
    } else {
        Reason::Undecided
    };
    query.answer(ctx, reason)
}

/// A failed proof is *not* evidence of a counterexample. To rule out a
/// point, assume just the retained guards, then try the requested polarity.
fn excludes(ctx: &Ctx<'_>, c: Expr, guards: &[Expr], wanted: Truth) -> Result<bool, Error> {
    let mut parts = Vec::new();
    for &g in guards {
        conjuncts(ctx, g, &mut parts)?;
    }
    if let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(c)?
        && function == F::Implies.id()
        && wanted == Truth::False
    {
        // A counterexample needs a true premise and a false conclusion.
        let mut under = guards.to_vec();
        under.push(*left);
        return match excludes(ctx, *right, &under, wanted) {
            Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            }) => Ok(true),
            r => r,
        };
    }
    let uniform = |ctx: &Ctx<'_>| -> Result<bool, Error> {
        let truth = if parts.contains(&c) {
            Truth::True
        } else {
            decide(ctx, c)?
        };
        let truth = if matches!(truth, Truth::True | Truth::False) {
            truth
        } else {
            let Some(bounds) = bounds::collect(ctx, &parts)? else {
                return Ok(true);
            };
            ranges::decide(ctx, c, &bounds)?
        };
        Ok(matches!(truth, Truth::True | Truth::False) && truth != wanted)
    };
    if parts.is_empty() {
        if uniform(ctx)? {
            return Ok(true);
        }
    } else {
        let facts = match implied_facts(ctx, &parts, &parts) {
            Ok(f) => f,
            Err(Error {
                kind: ErrorKind::Undefined { .. },
                ..
            }) => return Ok(true),
            Err(e) => return Err(e),
        };
        let entries: Vec<_> = facts.into_iter().map(|(e, k)| (e, k.to_facts())).collect();
        if ctx.with_assumed_facts(&entries, uniform)? {
            return Ok(true);
        }
    }
    // Conjunctions can be contradictory even when no atom has a fixed sign.
    let proof = require(ctx, c, wanted == Truth::True, &mut parts).and_then(|()| {
        if parts.is_empty() {
            return Ok(false);
        }
        implied_facts(ctx, &parts, &parts)?;
        incompatible(ctx, &parts)
    });
    match proof {
        Err(Error {
            kind: ErrorKind::Undefined { .. },
            ..
        }) => Ok(true),
        other => other,
    }
}

/// Necessary conjuncts of a potential witness. Reversing an order is
/// sound only on a total order; incomparable complex values are not reals.
fn require(ctx: &Ctx<'_>, c: Expr, positive: bool, out: &mut Vec<Expr>) -> Result<(), Error> {
    ctx.check()?;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(c)?
    {
        if function == F::Not.id() {
            return require(ctx, arguments[0], !positive, out);
        }
        if function == if positive { F::And } else { F::Or }.id() {
            for &part in arguments {
                require(ctx, part, positive, out)?;
            }
            return Ok(());
        }
        if !positive && let &[a, b] = arguments {
            let opposite = if function == F::Equal.id() {
                Some(F::NotEqual)
            } else if function == F::NotEqual.id() {
                Some(F::Equal)
            } else if ctx
                .facts(a)?
                .domain
                .standard
                .contains(verin_kernel::StandardDomain::REALS)
                && ctx
                    .facts(b)?
                    .domain
                    .standard
                    .contains(verin_kernel::StandardDomain::REALS)
            {
                [
                    (F::Greater, F::LessOrEqual),
                    (F::GreaterOrEqual, F::Less),
                    (F::Less, F::GreaterOrEqual),
                    (F::LessOrEqual, F::Greater),
                ]
                .into_iter()
                .find_map(|(f, other)| (f.id() == function).then_some(other))
            } else {
                None
            };
            if let Some(op) = opposite {
                out.push(ctx.construct_builtin(op, arguments)?);
                return Ok(());
            }
        }
    }
    if positive {
        conjuncts(ctx, c, out)
    } else {
        out.push(ctx.construct_builtin(F::Not, &[c])?);
        Ok(())
    }
}
