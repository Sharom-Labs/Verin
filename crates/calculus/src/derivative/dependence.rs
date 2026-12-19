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
        let mut stack = vec![(e, false)];
        while let Some((node, children_done)) = stack.pop() {
            if !children_done && self.masks.contains_key(&node) {
                continue;
            }
            let view = ctx.view(node)?;
            let children = children(&view);
            if !children_done {
                if children.0.is_none() && children.1.is_empty() {
                    let mask = self.leaf_mask(node, view);
                    self.masks.insert(node, mask);
                    continue;
                }
                ctx.check()?;
                stack.push((node, true));
                for child in children.0.iter().chain(children.1) {
                    if !self.masks.contains_key(child) {
                        stack.push((*child, false));
                    }
                }
                continue;
            }
            let mut mask = 0;
            for child in children.0.iter().chain(children.1) {
                mask |= self.masks[child];
            }
            if self.calls {
                mask |= self.positions(node);
            }
            self.masks.insert(node, mask);
        }
        Ok(self.masks[&e])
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
