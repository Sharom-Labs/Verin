//! The derivative of a piecewise value: branch by branch, conditions
//! unchanged. Each branch's definedness (its guards, and what dropping its
//! terms loses) stays on that branch, so each branch is differentiated
//! with its own requirements and memo.
//!
//! Wherever the chosen branch is the same on a neighborhood of the point
//! (always, when no condition mentions the variable), the result is the
//! derivative. On the boundary of a condition that mentions the variable
//! nothing is claimed: there the result is the chosen branch's derivative,
//! which may differ from the value's (`Piecewise((0, x = 0), otherwise=x)`
//! is `x`, but the formula gives 0 at 0).

use verin_kernel::{BuiltinFunction, Error, Expr};

use super::{Definedness, Differentiator, guard, strip};

impl Differentiator<'_, '_> {
    pub(super) fn piecewise(&mut self, arguments: &[Expr]) -> Result<Expr, Error> {
        self.cite("Verin.Rules.derivativePiecewise");
        let mut branches = Vec::with_capacity(arguments.len());
        for pair in arguments.as_chunks::<2>().0.iter() {
            branches.push(self.branch(pair[0])?);
            branches.push(pair[1]);
        }
        self.ctx
            .construct_builtin(BuiltinFunction::Piecewise, &branches)
    }

    /// The derivative of one branch value, guarded by what it needs.
    fn branch(&mut self, value: Expr) -> Result<Expr, Error> {
        let outer = std::mem::take(&mut self.definedness);
        let memo = std::mem::take(&mut self.memo);
        let result = strip(self.ctx, &mut self.definedness, value)
            .and_then(|value| self.derivative(value, self.variable));
        let own: Definedness = std::mem::replace(&mut self.definedness, outer);
        self.memo = memo;
        let result = result?;
        let guards = own.guards_for(self.ctx, &[result])?;
        guard(self.ctx, result, &guards)
    }
}
