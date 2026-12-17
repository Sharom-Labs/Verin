//! The chain rule through undefined functions:
//! `f(u₁, ..., uₖ)′ = Σ ∂ᵢf(u) · uᵢ′`, with `∂ᵢf` the head
//! `derivative_of(f, i)`, so `q(t)′` is `q′(t)` and higher orders nest
//! (`q″(t)`). Arguments without the variable contribute nothing.

use cedar_kernel::{Error, Expr};

use super::{Differentiator, no_rule};
use cedar_sets::derivative_of;

impl Differentiator<'_, '_> {
    /// The derivative of `head(arguments)`, which mentions the variable.
    pub(super) fn application(
        &mut self,
        e: Expr,
        head: Expr,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        if self.mentions(head)? || !derivative_of::is_differentiable_head(self.ctx, head)? {
            // A head that depends on the variable (or is not a function
            // Cedar knows how to differentiate through) has no rule.
            return Err(no_rule(self.ctx, e));
        }
        self.cite("Cedar.Rules.derivativeApplication");
        let mut terms = Vec::with_capacity(arguments.len());
        for (index, &argument) in arguments.iter().enumerate() {
            if !self.mentions(argument)? {
                continue;
            }
            let inner = self.node(argument)?;
            if inner == self.zero {
                continue;
            }
            if self.cites.is_some() {
                self.cite("Cedar.Rules.derivativeCoordinate");
                // The constructor inserts the new index into sorted heads.
                if let Some((_, outer)) = derivative_of::read(self.ctx, head)?
                    && outer > index + 1
                {
                    self.cite("Cedar.Rules.derivativePartialsPerm");
                }
            }
            let partial = derivative_of::build(self.ctx, head, index + 1)?;
            let outer = self.ctx.apply(partial, arguments)?;
            terms.push(self.multiply(&[outer, inner])?);
        }
        self.add(&terms)
    }
}
