//! `sinh`, `cosh`, and `tanh`.

use cedar_kernel::{Construction, Error, RuleOutcome};

use crate::names::Named;

pub(crate) fn construct(
    _construction: &mut Construction<'_, '_>,
    _named: Named,
) -> Result<RuleOutcome, Error> {
    Ok(RuleOutcome::Keep)
}
