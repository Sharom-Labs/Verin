//! Rewriting the most rapidly varying set in one variable `ω → 0⁺`.
//!
//! An element `exp(G₀)` of Ω containing no other element is chosen, with
//! `G = G₀` or `-G₀` so that `G → -∞`; then `ω = exp(G)`. Every element
//! `exp(h)` becomes `exp(h - c·G)·ω^c` with `c = lim h/G`, a nonzero
//! constant because `exp(h)` and `ω` are in one class; `h - c·G` varies
//! more slowly, so `exp(h - c·G)` is a coefficient for the expansion in
//! `ω`. Elements are rewritten innermost first, so an element inside
//! `h - c·G` is already replaced when its container is built.

use cedar_kernel::{BuiltinFunction, Expr, Integer, NodeView};
use cedar_rewriting::substitute_exact;

use super::Gruntz;
use crate::handles::HandleSet;
use crate::limit::outcome::{Outcome, Stop};

impl Gruntz<'_, '_> {
    /// `e` in terms of `ω`, and the expression of `log ω`.
    pub(crate) fn rewrite(&mut self, e: Expr, elements: &[Expr]) -> Result<(Expr, Expr), Stop> {
        let ctx = self.ctx;
        // Innermost first: by how many other elements each contains.
        let mut ordered = Vec::with_capacity(elements.len());
        for &element in elements {
            let inside = contained(self, element, elements)?;
            ordered.push((inside, element));
        }
        ordered.sort_by_key(|&(inside, _)| inside);
        let argument = |e: Expr| -> Result<Expr, Stop> {
            match ctx.view(e)? {
                NodeView::Call { arguments, .. } => Ok(arguments[0]),
                _ => Err(Stop::Undecided),
            }
        };
        let g0 = argument(ordered[0].1)?;
        let g = match self.sign(g0)? {
            1 => ctx.multiply(ctx.integer(Integer::from_i64(-1))?, g0)?,
            -1 => g0,
            _ => return Err(Stop::Undecided),
        };
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let reciprocal_g = ctx.power(g, minus_one)?;
        let mut replacements: Vec<(Expr, Expr)> = Vec::with_capacity(ordered.len());
        for &(_, element) in &ordered {
            let h = argument(element)?;
            let c = match self.limit(ctx.multiply(h, reciprocal_g)?)? {
                Outcome::Value(c) if !self.mentions(c)? => c,
                _ => return Err(Stop::Undecided),
            };
            let rest = ctx.add(h, ctx.multiply(ctx.multiply(minus_one, c)?, g)?)?;
            let rest = substitute_exact(ctx, rest, &replacements)?;
            if self.mentions_any(rest, &ordered)? {
                return Err(Stop::Undecided);
            }
            let exponential = ctx.construct_builtin(BuiltinFunction::Exp, &[rest])?;
            let power = ctx.power(self.omega, c)?;
            replacements.push((element, ctx.multiply(exponential, power)?));
        }
        self.cite("Cedar.Rules.gruntzRewrite");
        Ok((substitute_exact(ctx, e, &replacements)?, g))
    }

    /// Whether `e` still contains an element of Ω.
    fn mentions_any(&self, e: Expr, ordered: &[(usize, Expr)]) -> Result<bool, Stop> {
        let mut seen = HandleSet::default();
        let mut stack = vec![e];
        while let Some(node) = stack.pop() {
            if !seen.insert(node) {
                continue;
            }
            if ordered.iter().any(|&(_, element)| element == node) {
                return Ok(true);
            }
            push_children(self.ctx, node, &mut stack)?;
        }
        Ok(false)
    }
}

pub(super) fn push_children(
    ctx: &cedar_kernel::Ctx<'_>,
    node: Expr,
    stack: &mut Vec<Expr>,
) -> Result<(), Stop> {
    match ctx.view(node)? {
        NodeView::Call { arguments, .. } | NodeView::Apply { arguments, .. } => {
            stack.extend_from_slice(arguments)
        }
        NodeView::Guarded { value, conditions } => {
            stack.push(value);
            stack.extend_from_slice(conditions);
        }
        _ => {}
    }
    Ok(())
}

/// How many other elements `element` contains.
fn contained(gruntz: &Gruntz<'_, '_>, element: Expr, elements: &[Expr]) -> Result<usize, Stop> {
    let mut seen = HandleSet::default();
    let mut stack = Vec::new();
    push_children(gruntz.ctx, element, &mut stack)?;
    let mut count = 0;
    while let Some(node) = stack.pop() {
        if !seen.insert(node) {
            continue;
        }
        if elements.contains(&node) {
            count += 1;
        }
        push_children(gruntz.ctx, node, &mut stack)?;
    }
    Ok(count)
}
