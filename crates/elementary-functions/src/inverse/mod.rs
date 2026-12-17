//! `arcsin`, `arccos`, `arctan`, `arsinh`, `arcosh`, `artanh`, and
//! `arctan2`.

use cedar_kernel::{Construction, Error, RuleOutcome};

use crate::names::Named;

pub(crate) fn construct(
    _construction: &mut Construction<'_, '_>,
    _named: Named,
) -> Result<RuleOutcome, Error> {
    Ok(RuleOutcome::Keep)
}

pub(crate) fn construct_arctan2(
    _construction: &mut Construction<'_, '_>,
) -> Result<RuleOutcome, Error> {
    Ok(RuleOutcome::Keep)
}
