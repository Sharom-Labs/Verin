//! Cheap construction under the guards already lifted by a strict call.

use verin_kernel::{Ctx, Error, Expr, GuardRewriteHead, IdSet, NodeView};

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
    let mut rebuild = Rebuild::for_siblings(&keys);
    let result = ctx.with_assumed_facts(&facts, |scoped| {
        let mut rewritten = Vec::with_capacity(arguments.len());
        for &e in arguments {
            let value = match ctx.view(e)? {
                NodeView::Guarded { value, .. } => value,
                _ => e,
            };
            let value = if let Some(cached) = ctx.guard_rewrite_cached(guards, value) {
                cached
            } else {
                let result = rebuild.run(scoped, value)?;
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
