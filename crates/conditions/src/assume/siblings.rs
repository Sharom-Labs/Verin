//! Cheap construction under the guards already lifted by a strict call.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, GuardRewriteHead, IdSet, NodeView,
};

use super::{Known, Rebuild, conjuncts, implied_facts};

pub(super) fn rewrite(
    ctx: &Ctx<'_>,
    head: GuardRewriteHead,
    arguments: &[Expr],
    guards: &[Expr],
) -> Result<Option<Expr>, Error> {
    let mut parts = Vec::new();
    for &g in guards {
        conjuncts(ctx, g, &mut parts)?;
    }
    let mut facts = Vec::new();
    let mut keys = IdSet::default();
    for (key, known) in implied_facts(ctx, &parts, &parts)? {
        if known != Known::of(&*ctx.facts(key)?).closed() {
            facts.push((key, known.to_facts()));
            keys.insert(key);
        }
    }
    if keys.is_empty() {
        return Ok(None);
    }
    let mut rebuild = Rebuild::for_siblings(keys);
    use BuiltinFunction as F;
    let in_order = matches!(head, GuardRewriteHead::Call(function)
        if [F::And, F::Or, F::Implies].iter().any(|connective| connective.id() == function));
    let result = ctx.with_assumed_facts(&facts, |scoped| {
        let mut rewritten = Vec::with_capacity(arguments.len());
        for &e in arguments {
            // A later argument of a connective keeps conditions of its own.
            let value = match ctx.view(e)? {
                NodeView::Guarded { value, conditions }
                    if conditions.iter().all(|c| guards.contains(c)) =>
                {
                    value
                }
                _ => e,
            };
            let value = if let Some(cached) = ctx.guard_rewrite_cached(guards, value) {
                cached
            } else {
                let result = match rebuild.run(scoped, value) {
                    // The whole may be decided before it is read.
                    Err(error)
                        if matches!(error.kind, ErrorKind::Undefined { .. })
                            && !rewritten.is_empty()
                            && in_order =>
                    {
                        rewritten.push(value);
                        continue;
                    }
                    result => result?,
                };
                ctx.remember_guard_rewrite(guards, value, result);
                result
            };
            rewritten.push(value);
        }
        match head {
            GuardRewriteHead::Call(function) => scoped.construct(function, &rewritten),
            GuardRewriteHead::Apply(head) => scoped.apply(head, &rewritten),
        }
    })?;
    if !matches!(ctx.view(result)?, NodeView::Guarded { .. }) {
        ctx.remember_guard_rewrite(guards, result, result);
    }
    ctx.guarded(result, guards).map(Some)
}
