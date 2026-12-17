//! Facts of kept calls of the inverse trigonometric and hyperbolic
//! functions.

use cedar_kernel::{Ctx, Expr, Facts};

use crate::names::Named;

pub(crate) fn compute(_ctx: &Ctx<'_>, _named: Named, _arguments: &[Expr]) -> Facts {
    Facts::default()
}
