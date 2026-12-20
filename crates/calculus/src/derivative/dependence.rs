//! Which of up to 64 variables each node mentions, as a bit mask, computed
//! once per node and shared by every derivative of one call (a Jacobian's
//! columns read the same masks).

use verin_kernel::{Ctx, Error, Expr, IdMap, NodeView};

/// How many variables one mask holds.
pub(crate) const VARIABLES_PER_MASK: usize = 64;

/// The variables (at most 64), and each visited node's mask: bit `i` is set
/// when the node mentions `variables[i]`.
pub(crate) struct Dependence {
    variables: Vec<Expr>,
    /// Whether some variable is a call (`q(t)`), not a symbol: then inner
    /// nodes are compared with the variables too.
    calls: bool,
    /// For wider Jacobians, avoid scanning all variables at every leaf.
    positions: Option<IdMap<Expr, u64>>,
    masks: IdMap<Expr, u64>,
}

impl Dependence {
    /// Masks for `variables` (symbols or calls, at most 64).
    pub(crate) fn new(ctx: &Ctx<'_>, variables: Vec<Expr>) -> Result<Dependence, Error> {
        debug_assert!(variables.len() <= VARIABLES_PER_MASK);
        let mut calls = false;
        for &variable in &variables {
            calls |= !matches!(ctx.view(variable)?, NodeView::Symbol(_));
        }
        let positions = (variables.len() >= 8).then(|| {
            let mut positions = IdMap::default();
            for (index, &variable) in variables.iter().enumerate() {
                *positions.entry(variable).or_default() |= 1 << index;
            }
            positions
        });
        Ok(Dependence {
            variables,
            calls,
            positions,
            masks: IdMap::default(),
        })
    }

    /// The variable at `index`.
    pub(crate) fn variable(&self, index: usize) -> Expr {
        self.variables[index]
    }

    /// Whether `e` mentions variable `index`.
    pub(crate) fn mentions(&mut self, ctx: &Ctx<'_>, e: Expr, index: usize) -> Result<bool, Error> {
        Ok(self.mask(ctx, e)? & (1 << index) != 0)
    }

    /// The mask of `e`. Iterative, so deep expressions cannot overflow the
    /// stack: children first, then the node.
    pub(crate) fn mask(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
        if let Some(&mask) = self.masks.get(&e) {
            return Ok(mask);
        }
        let mut stack: Vec<Frame<'_>> = Vec::new();
        let mut next = e;
        loop {
            let mut mask = if let Some(&known) = self.masks.get(&next) {
                known
            } else {
                let view = ctx.view(next)?;
                let (head, arguments) = children(&view);
                if head.is_some() || !arguments.is_empty() {
                    ctx.check()?;
                    let mut frame = Frame {
                        node: next,
                        arguments,
                        mask: if self.calls { self.positions(next) } else { 0 },
                    };
                    next = head
                        .or_else(|| frame.next_child())
                        .expect("nonempty children");
                    stack.push(frame);
                    continue;
                }
                let mask = self.leaf_mask(next, view);
                self.masks.insert(next, mask);
                mask
            };
            loop {
                let Some(frame) = stack.last_mut() else {
                    return Ok(mask);
                };
                frame.mask |= mask;
                if let Some(child) = frame.next_child() {
                    next = child;
                    break;
                }
                mask = frame.mask;
                self.masks.insert(frame.node, mask);
                stack.pop();
            }
        }
    }

    /// A symbol's mask: the positions it holds among the variables.
    fn leaf_mask(&self, node: Expr, view: NodeView<'_>) -> u64 {
        if !matches!(view, NodeView::Symbol(_)) {
            return 0;
        }
        self.positions(node)
    }

    /// The positions `node` holds among the variables.
    fn positions(&self, node: Expr) -> u64 {
        if let Some(positions) = &self.positions {
            return positions.get(&node).copied().unwrap_or(0);
        }
        let mut mask = 0;
        for (index, &variable) in self.variables.iter().enumerate() {
            if variable == node {
                mask |= 1 << index;
            }
        }
        mask
    }
}

/// An unfinished node: accumulate child masks as they arrive rather than
/// re-reading the node and looking them all up again in a second pass.
struct Frame<'w> {
    node: Expr,
    arguments: &'w [Expr],
    mask: u64,
}

impl Frame<'_> {
    fn next_child(&mut self) -> Option<Expr> {
        let (&next, rest) = self.arguments.split_first()?;
        self.arguments = rest;
        Some(next)
    }
}

/// A node's children: an optional first one (a head, a guarded value, a
/// lambda's body) and the rest.
fn children<'w>(view: &NodeView<'w>) -> (Option<Expr>, &'w [Expr]) {
    match *view {
        NodeView::Call { arguments, .. } => (None, arguments),
        NodeView::Apply { head, arguments } => (Some(head), arguments),
        NodeView::Guarded { value, conditions } => (Some(value), conditions),
        NodeView::Lambda { body, .. } => (Some(body), &[]),
        _ => (None, &[]),
    }
}
