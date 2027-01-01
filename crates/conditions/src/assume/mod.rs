//! `e.assume(condition)`: attaches the condition as a guard and applies the
//! construction rewrites the facts it implies enable, so that a fact
//! assumed later gives the same result as one declared up front.
//!
//! 1. The value's guards and the new condition are split into conjuncts.
//!    New conjuncts the symbols' domains already prove are dropped.
//! 2. Each conjunct is read as facts about the expressions it mentions
//!    (`t >= 0`: `t` is a nonnegative real). A conjunct contradicting the
//!    facts in effect raises `Undefined`.
//! 3. Inside `Ctx::with_assumed_facts`, every part of the value that
//!    mentions such an expression is rebuilt through construction, so rules
//!    read the implied facts exactly as if they were declared.
//! 4. All conjuncts are attached to the result as guards: the facts hold
//!    only where they do.

mod decision;
mod facts;
mod implied;
mod rebuild;
mod siblings;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdSet, NodeView, RegistrationError,
    RegistryBuilder, Value,
};

use facts::Known;
use implied::implications;
use rebuild::Rebuild;

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    decision::register(builder)?;
    builder.guard_rewrite(siblings::rewrite)?;
    builder.operation("assume", operation)
}

fn operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    match arguments {
        [Value::Expr(expression), Value::Expr(condition), tail @ ..]
            if matches!(tail, [] | [Value::Bool(_)]) =>
        {
            let refine = matches!(tail, [Value::Bool(true)]);
            assume(ctx, ctx.force(*expression)?, ctx.force(*condition)?, refine).map(Value::Expr)
        }
        _ => Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "condition".into(),
            },
            "assume takes an expression and a condition such as x.equal_to(0), not a boolean; refine must be a boolean",
        )),
    }
}

fn assume(ctx: &Ctx<'_>, expression: Expr, condition: Expr, refine: bool) -> Result<Expr, Error> {
    let mut guards = Vec::new();
    let value = strip(ctx, expression, &mut guards)?;
    // Guards floated out of the new condition are themselves new premises.
    // They must survive even if its unguarded value is provably true.
    let mut premises = Vec::new();
    let condition = strip(ctx, condition, &mut premises)?;
    check_condition(ctx, condition)?;
    let mut new = Vec::new();
    for premise in premises {
        conjuncts(ctx, premise, &mut new)?;
    }
    conjuncts(ctx, condition, &mut new)?;
    let stored = |e: Expr| ctx.facts(e).map(|facts| Known::of(&facts).closed());
    let mut kept = Vec::with_capacity(new.len());
    for conjunct in new {
        if proved(ctx, conjunct, &stored)? {
            continue;
        }
        // Comparisons to zero are read exactly by the implication pass
        // below. Do not build an auxiliary difference or record its steps.
        if !sign_test(ctx, conjunct)? {
            match verin_core_functions::decide(ctx, conjunct)? {
                verin_kernel::Truth::False => return Err(contradiction(conjunct)),
                verin_kernel::Truth::True if total_truth(ctx, conjunct, &stored)? => continue,
                _ => {}
            }
        }
        kept.push(conjunct);
    }
    if kept.is_empty() {
        return Ok(expression);
    }
    if guards.is_empty() {
        if decision::incompatible(ctx, &kept)? {
            return Err(contradiction(condition));
        }
        return rebuild_under(ctx, value, &kept, &kept, refine);
    }
    // Old guards the new conditions prove are dropped, as `x != 0` once
    // `x > 0` is attached: only the new conditions (which all stay) serve as
    // proof, so two guards can never justify dropping each other.
    let given = implied_facts(ctx, &kept, &kept)?;
    let under_new = |e: Expr| -> Result<Known, Error> {
        Ok(match given.iter().find(|(key, _)| *key == e) {
            Some((_, known)) => *known,
            None => stored(e)?,
        })
    };
    let mut all = Vec::new();
    for guard in guards {
        let mut parts = Vec::new();
        conjuncts(ctx, guard, &mut parts)?;
        for part in parts {
            if !proved(ctx, part, &under_new)? {
                all.push(part);
            }
        }
    }
    all.extend_from_slice(&kept);
    if decision::incompatible(ctx, &all)? {
        return Err(contradiction(condition));
    }
    rebuild_under(ctx, value, &all, &kept, refine)
}

/// The canonical guard list is also the immutable work list. Unlike a
/// mutable dirty bit, it survives sharing, serialization and cache replay.
#[doc(hidden)]
pub fn refine_guarded(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    let NodeView::Guarded { value, conditions } = ctx.view(e)? else {
        return Ok(e);
    };
    let mut parts = Vec::new();
    for &g in conditions {
        conjuncts(ctx, g, &mut parts)?;
    }
    if parts.is_empty() {
        return Ok(e);
    }
    rebuild_under(ctx, value, &parts, &parts, true)
}

fn rebuild_under(
    ctx: &Ctx<'_>,
    value: Expr,
    all: &[Expr],
    kept: &[Expr],
    refine: bool,
) -> Result<Expr, Error> {
    let mut assumed = Vec::new();
    for (key, known) in implied_facts(ctx, all, kept)? {
        // Only expressions whose facts grew need the scoped view.
        if known != Known::of(&*ctx.facts(key)?).closed() {
            assumed.push((key, known));
        }
    }
    // A newly attached fact must not opt earlier, unrelated restrictions
    // in to heavy refinement. Older premises supply context, not targets.
    let mut keys: IdSet<Expr> = if refine && kept.len() != all.len() {
        implied_facts(ctx, kept, kept)?
            .into_iter()
            .map(|(key, _)| key)
            .collect()
    } else {
        assumed.iter().map(|(key, _)| *key).collect()
    };
    let mut replacements = verin_kernel::IdMap::default();
    if refine {
        for &part in kept {
            ctx.check()?;
            if let NodeView::Call {
                function,
                arguments: [a, b],
            } = ctx.view(part)?
                && function == BuiltinFunction::Equal.id()
            {
                for (key, literal) in [(*a, *b), (*b, *a)] {
                    if matches!(
                        ctx.view(literal)?,
                        NodeView::Integer(_) | NodeView::Rational(_)
                    ) && match ctx.view(key)? {
                        NodeView::Symbol(_) => true,
                        NodeView::Call { function, .. } => ctx
                            .registry()
                            .function_descriptor(function)
                            .is_some_and(|f| !f.properties.holds_arguments),
                        _ => false,
                    } && ctx.facts(key)?.is_finite_scalar()
                    {
                        keys.insert(key);
                        replacements.insert(key, literal);
                    }
                }
            }
        }
    }
    if keys.is_empty() {
        return ctx.guarded(value, all);
    }
    let entries: Vec<_> = assumed
        .iter()
        .map(|(key, known)| (*key, known.to_facts()))
        .collect();
    let rebuilt = ctx.with_assumed_facts(&entries, |ctx| {
        Rebuild::new(keys, refine, replacements).run(ctx, value)
    })?;
    ctx.guarded(rebuilt, all)
}

/// The value inside a guard, adding the guard's conditions to `guards`.
fn strip(ctx: &Ctx<'_>, e: Expr, guards: &mut Vec<Expr>) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            guards.extend_from_slice(conditions);
            value
        }
        _ => e,
    })
}

/// A number is not a condition: usually a value was passed where a
/// relation such as `x.equal_to(0)` was meant.
fn check_condition(ctx: &Ctx<'_>, condition: Expr) -> Result<(), Error> {
    use BuiltinFunction as F;
    if let NodeView::Call { function, .. } = ctx.view(condition)?
        && [
            F::Equal,
            F::NotEqual,
            F::Less,
            F::LessOrEqual,
            F::Greater,
            F::GreaterOrEqual,
            F::Element,
            F::And,
            F::Or,
            F::Not,
            F::Implies,
            F::ForAll,
            F::Exists,
            F::True,
            F::False,
        ]
        .iter()
        .any(|f| f.id() == function)
    {
        return Ok(());
    }
    Err(Error::new(
        ErrorKind::InvalidArgument {
            parameter: "condition".into(),
        },
        "expected a condition such as x.equal_to(0) or x >= 0, not a number or boolean",
    ))
}

/// Splits nested `and`s; drops `true`; `false` raises. The condition is taken
/// to hold, so a guard inside it holds too.
fn conjuncts(ctx: &Ctx<'_>, condition: Expr, out: &mut Vec<Expr>) -> Result<(), Error> {
    if let NodeView::Guarded { value, conditions } = ctx.view(condition)? {
        for &guard in conditions {
            conjuncts(ctx, guard, out)?;
        }
        return conjuncts(ctx, value, out);
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
    {
        if function == BuiltinFunction::And.id() {
            for &argument in arguments {
                conjuncts(ctx, argument, out)?;
            }
            return Ok(());
        }
        if function == BuiltinFunction::True.id() {
            return Ok(());
        }
        if function == BuiltinFunction::False.id() {
            return Err(contradiction(condition));
        }
    }
    out.push(condition);
    Ok(())
}

fn sign_test(ctx: &Ctx<'_>, part: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(part)?
    else {
        return Ok(false);
    };
    use BuiltinFunction as F;
    Ok([
        F::Equal,
        F::NotEqual,
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
    ]
    .iter()
    .any(|f| f.id() == function)
        && [a, b]
            .iter()
            .any(|e| matches!(ctx.view(**e),Ok(NodeView::Integer(n)) if n.is_zero())))
}

/// A decision is relative to defined inputs. Only erase a guard when
/// its operands are independently known to be defined everywhere.
fn total_truth(
    ctx: &Ctx<'_>,
    part: Expr,
    stored: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(part)?
    else {
        return Ok(false);
    };
    use BuiltinFunction as F;
    if function == F::Element.id() {
        // `0 ∈ {0, 1/a}` needs the set to exist, too.
        return verin_core_functions::condition_is_total(ctx, part);
    }
    let operands = if [
        F::Equal,
        F::NotEqual,
        F::Less,
        F::LessOrEqual,
        F::Greater,
        F::GreaterOrEqual,
    ]
    .iter()
    .any(|f| f.id() == function)
    {
        arguments
    } else {
        return Ok(false);
    };
    defined(ctx, operands, stored)
}

/// Whether `facts` prove `condition`: an exact reading of it that the facts
/// already include, or membership in the very set a symbol was declared in.
fn proved(
    ctx: &Ctx<'_>,
    condition: Expr,
    facts: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(condition)?
        && function == BuiltinFunction::Element.id()
        && let [member, set] = arguments
        && ctx.facts(*member)?.domain.custom == Some(*set)
    {
        // A piecewise value has the set of its branches, also where no
        // branch is chosen.
        return defined(ctx, std::slice::from_ref(member), facts);
    }
    for implication in implications(ctx, condition, facts)? {
        if implication.exact
            && facts(implication.key)?.includes(implication.known.closed())
            && let NodeView::Call { arguments, .. } = ctx.view(condition)?
        {
            return defined(ctx, arguments, facts);
        }
    }
    Ok(false)
}

/// Stored signs hold only where the operands are defined. Before dropping a
/// true comparison, establish that domain independently, using only retained
/// premises. Unknown operations may be partial, so keep their comparisons.
fn defined(
    ctx: &Ctx<'_>,
    operands: &[Expr],
    facts: &dyn Fn(Expr) -> Result<Known, Error>,
) -> Result<bool, Error> {
    let mut pending = operands.to_vec();
    let mut seen = IdSet::default();
    while let Some(e) = pending.pop() {
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_) => {}
            NodeView::Call {
                function,
                arguments,
            } => {
                ctx.check()?;
                if function == BuiltinFunction::Power.id() {
                    if !facts(arguments[0])?.has(verin_kernel::FactBits::NONZERO)
                        && !facts(arguments[1])?.nonnegative()
                    {
                        return Ok(false);
                    }
                } else if function != BuiltinFunction::Add.id()
                    && function != BuiltinFunction::Multiply.id()
                {
                    return Ok(false);
                }
                for &argument in arguments {
                    if !facts(argument)?.finite() {
                        return Ok(false);
                    }
                    pending.push(argument);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The facts the conditions imply, per expression, joined with the stored
/// facts and closed; sorted canonically. Raises if they contradict, naming
/// the condition involved if it is one of `new`, else the first of `new`.
fn implied_facts(
    ctx: &Ctx<'_>,
    conditions: &[Expr],
    new: &[Expr],
) -> Result<Vec<(Expr, Known)>, Error> {
    let mut table: Vec<(Expr, Known)> = Vec::new();
    // Each pass lets a relation see facts another relation derived. Facts
    // only grow in a finite lattice, so reach closure regardless of guard
    // ordering. The per-condition check charges the enclosing run budget.
    loop {
        let mut changed = false;
        for &condition in conditions {
            ctx.check()?;
            let current = |e: Expr| -> Result<Known, Error> {
                let stored = Known::of(&*ctx.facts(e)?);
                Ok(match table.iter().find(|(key, _)| *key == e) {
                    Some((_, known)) => stored.join(*known).closed(),
                    None => stored.closed(),
                })
            };
            let found = implications(ctx, condition, &current)?;
            for implication in found {
                let stored = Known::of(&*ctx.facts(implication.key)?);
                let entry = match table.iter_mut().find(|(key, _)| *key == implication.key) {
                    Some((_, known)) => known,
                    None => {
                        table.push((implication.key, stored.closed()));
                        &mut table.last_mut().expect("just pushed").1
                    }
                };
                let joined = entry.join(implication.known).closed();
                if joined.contradictory() {
                    let blamed = if new.contains(&condition) {
                        condition
                    } else {
                        new[0]
                    };
                    return Err(contradiction(blamed));
                }
                if joined != *entry {
                    *entry = joined;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    table.sort_by(|(a, _), (b, _)| ctx.compare(*a, *b));
    Ok(table)
}

fn contradiction(condition: Expr) -> Error {
    Error::new(
        ErrorKind::Undefined {
            condition: Some(condition),
        },
        "the condition contradicts what the value already carries (its domains and guards), so no value satisfies both",
    )
}
