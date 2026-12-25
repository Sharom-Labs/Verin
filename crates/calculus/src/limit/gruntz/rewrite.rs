//! Rewriting the most rapidly varying set in one variable `ω → 0⁺`.
//!
//! An element `exp(G₀)` of Ω containing no other element is chosen, with
//! `G = G₀` or `-G₀` so that `G → -∞`; then `ω = exp(G)`. Every element
//! `exp(h)` becomes `exp(h - c·G)·ω^c` with `c = lim h/G`, a nonzero
//! constant because `exp(h)` and `ω` are in one class; `h - c·G` varies
//! more slowly, so `exp(h - c·G)` is a coefficient for the expansion in
//! `ω`. Elements are rewritten innermost first, so an element inside
//! `h - c·G` is already replaced when its container is built.
//!
//! `G₀` must be real on a tail, up to a constant `k` added to it
//! (`exp(y + 4ⅈ) = exp(4ⅈ)·ω⁻¹`): the expansion takes `ω` for a positive
//! real, and `log ω` for `G` ([`super::real`]).

use verin_kernel::{BuiltinFunction, Expr, IdSet, Integer, NodeView};
use verin_rewriting::substitute_exact;

use super::Gruntz;
use crate::limit::outcome::{Outcome, Stop, soften};

impl Gruntz<'_, '_> {
    /// `e` in terms of `ω`, and the expression of `log ω`.
    pub(crate) fn rewrite(&mut self, e: Expr, elements: &[Expr]) -> Result<(Expr, Expr), Stop> {
        let ctx = self.ctx;
        // Every pair of scales needs a containment comparison, even if
        // their individual limits were cached. Charge that work before
        // starting another rewrite (notably for a tower of powers).
        let pairs = elements
            .len()
            .saturating_mul(elements.len().saturating_sub(1));
        if pairs >= super::BUDGET.saturating_sub(self.spent) as usize {
            return Err(Stop::Undecided);
        }
        self.spent += pairs as u32;
        // Innermost first: by how many other elements each contains.
        let mut ordered = Vec::with_capacity(elements.len());
        if let [only] = elements {
            ordered.push((0, *only));
        } else {
            for &element in elements {
                let inside = contained(self, element, elements)?;
                ordered.push((inside, element));
            }
            ordered.sort_by_key(|&(inside, _)| inside);
        }
        let argument = |e: Expr| -> Result<Expr, Stop> {
            match ctx.view(e)? {
                NodeView::Call { arguments, .. } => Ok(arguments[0]),
                _ => Err(Stop::Undecided),
            }
        };
        // `ω` must be a positive real: an innermost element with a real
        // exponent, up to a constant.
        let mut chosen = None;
        for index in 0..ordered.len() {
            if ordered[index].0 != ordered[0].0 {
                break;
            }
            if let Some(parts) = soften(self.real_exponent(argument(ordered[index].1)?))? {
                chosen = Some((index, parts));
                break;
            }
        }
        let Some((index, (g0, constant))) = chosen else {
            return Err(Stop::Undecided);
        };
        ordered.swap(0, index);
        let representative = ordered[0].1;
        let sign = self.sign(g0)?;
        let (g, replacement) = match sign {
            1 => {
                let minus_one = ctx.integer(Integer::from_i64(-1))?;
                (
                    ctx.multiply(minus_one, g0)?,
                    ctx.power(self.omega, minus_one)?,
                )
            }
            -1 => (g0, self.omega),
            _ => return Err(Stop::Undecided),
        };
        let replacement = match constant {
            Some(c) => ctx.multiply(
                ctx.construct_builtin(BuiltinFunction::Exp, &[c])?,
                replacement,
            )?,
            None => replacement,
        };
        // For the representative, h is g or -g, up to a constant: exp(h) is
        // just ω or 1/ω. No limit of a ratio or exponential of a remainder is
        // needed for this replacement.
        let mut replacements: Vec<(Expr, Expr)> = Vec::with_capacity(ordered.len());
        replacements.push((representative, replacement));
        if ordered.len() == 1 {
            self.cite("Verin.Rules.gruntzRewrite");
            return Ok((substitute_exact(ctx, e, &replacements)?, g));
        }
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let reciprocal_g = ctx.power(g, minus_one)?;
        for &(_, element) in &ordered[1..] {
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
        self.cite("Verin.Rules.gruntzRewrite");
        Ok((substitute_exact(ctx, e, &replacements)?, g))
    }

    /// Whether `e` still contains an element of Ω.
    fn mentions_any(&self, e: Expr, ordered: &[(usize, Expr)]) -> Result<bool, Stop> {
        let mut seen = IdSet::default();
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
    ctx: &verin_kernel::Ctx<'_>,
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
    let mut seen = IdSet::default();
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
