//! A uniform answer holds throughout the defined domain, which may be
//! empty. Only a checked point can prove existence (or refute universality).
mod witness;
use super::{check_condition, conjuncts, implied_facts, strip};
use verin_core_functions::decide;
use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, NodeView, RegistrationError,
    RegistryBuilder, Truth, Value,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.operation("always", |ctx, args| query(ctx, args, Query::Always))?;
    builder.operation("sometimes", |ctx, args| query(ctx, args, Query::Sometimes))?;
    builder.operation("allows", |ctx, args| query(ctx, args, Query::Allows))
}

#[derive(Clone, Copy)]
enum Query {
    Always,
    Sometimes,
    Allows,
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
                }) => return Ok(Value::Truth(Truth::False)),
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
    check_condition(ctx, c)?;
    let wanted = if matches!(query, Query::Always) {
        Truth::False
    } else {
        Truth::True
    };
    let answer = if excludes(ctx, c, &guards, wanted)? {
        // No witness, by contradiction or a uniform decision.
        if wanted == Truth::True {
            Truth::False
        } else {
            Truth::True
        }
    } else if witness::find(ctx, c, &guards, target, wanted)? {
        wanted
    } else {
        Truth::Unknown
    };
    Ok(Value::Truth(answer))
}

/// A failed proof is *not* evidence of a counterexample. To rule out a
/// point, assume just the retained guards, then try the requested polarity.
fn excludes(ctx: &Ctx<'_>, c: Expr, guards: &[Expr], wanted: Truth) -> Result<bool, Error> {
    let mut parts = Vec::new();
    for &g in guards {
        conjuncts(ctx, g, &mut parts)?;
    }
    let uniform = |ctx: &Ctx<'_>| -> Result<bool, Error> {
        let truth = if parts.contains(&c) {
            Truth::True
        } else {
            decide(ctx, c)?
        };
        Ok(truth != Truth::Unknown && truth != wanted)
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
    let premise = if wanted == Truth::True {
        c
    } else {
        ctx.construct_builtin(F::Not, &[c])?
    };
    let proof = conjuncts(ctx, premise, &mut parts).and_then(|()| {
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

pub(super) fn incompatible(ctx: &Ctx<'_>, parts: &[Expr]) -> Result<bool, Error> {
    for &part in parts {
        ctx.check()?;
        if let NodeView::Call {
            function,
            arguments: [arg],
        } = ctx.view(part)?
            && function == F::Not.id()
            && parts.contains(arg)
        {
            return Ok(true);
        }
    }
    Ok(false)
}
