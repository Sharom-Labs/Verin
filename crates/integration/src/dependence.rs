//! Which parts of an expression depend on the integration variable.

use std::collections::HashMap;

use cedar_kernel::{Ctx, Error, Expr, NodeView};

pub(crate) struct Dependence {
    variable: Expr,
    memo: HashMap<Expr, bool>,
}

impl Dependence {
    pub(crate) fn new(variable: Expr) -> Self {
        Dependence {
            variable,
            memo: HashMap::new(),
        }
    }

    pub(crate) fn variable(&self) -> Expr {
        self.variable
    }

    /// Whether `e` mentions the variable.
    pub(crate) fn mentions(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if e == self.variable {
            return Ok(true);
        }
        if let Some(&known) = self.memo.get(&e) {
            return Ok(known);
        }
        let result = match ctx.view(e)? {
            NodeView::Call { arguments, .. } => self.any(ctx, arguments)?,
            NodeView::Apply { head, arguments } => {
                self.mentions(ctx, head)? || self.any(ctx, arguments)?
            }
            NodeView::Guarded { value, conditions } => {
                self.mentions(ctx, value)? || self.any(ctx, conditions)?
            }
            NodeView::Lambda { body, .. } => self.mentions(ctx, body)?,
            NodeView::Pending(_) => {
                let forced = ctx.force(e)?;
                self.mentions(ctx, forced)?
            }
            _ => false,
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    fn any(&mut self, ctx: &Ctx<'_>, parts: &[Expr]) -> Result<bool, Error> {
        for &part in parts {
            if self.mentions(ctx, part)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
