//! Bessel J with the standard integer-order extension at zero.

use verin_kernel::{
    Construction, Error, Integer, NodeView, RegistrationError, RegistryBuilder, RuleOutcome,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(super::descriptor("bessel_j", 2, Some(construct), None))?;
    Ok(())
}

fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = step.ctx();
    let &[order, arg] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if let NodeView::Integer(n) = ctx.view(order)?
        && matches!(ctx.view(arg)?, NodeView::Integer(x) if x.signum() == 0)
    {
        step.cite("Verin.Rules.besselJAtZero");
        return Ok(RuleOutcome::Replace(ctx.integer(if n.signum() == 0 {
            Integer::ONE
        } else {
            Integer::ZERO
        })?));
    }
    Ok(RuleOutcome::Keep)
}
