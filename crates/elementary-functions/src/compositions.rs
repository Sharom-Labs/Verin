//! A function after its inverse: `sin(arcsin z) = z`, `cos(arccos z) = z`,
//! `sinh(arsinh z) = z`, `cosh(arcosh z) = z` for every complex `z`, and
//! `tan(arctan z) = z`, `tanh(artanh z) = z` where the inverse is defined
//! (the rewrite loses `1 ± z² ≠ 0`, so it becomes a guard). The other order
//! (`arcsin(sin z) = z`) holds only on a strip and is never applied
//! (lean/Cedar/MustFail/InverseFunctions.lean).

use cedar_kernel::{Construction, Error, Expr};

use crate::guards::require_nonzero;
use crate::inverse::one_plus_square;
use crate::names::Named;

/// The functions whose inverse is a named function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Outer {
    Sine,
    Cosine,
    Tangent,
    HyperbolicSine,
    HyperbolicCosine,
    HyperbolicTangent,
}

/// `z` when `argument` is `inverse(z)` of `outer`, with its theorem and
/// any guard.
pub(crate) fn inverse_argument(
    construction: &mut Construction<'_, '_>,
    outer: Outer,
    argument: Expr,
) -> Result<Option<Expr>, Error> {
    let ctx = construction.ctx();
    let Some((inner, &[z])) = Named::call_of(ctx, argument)? else {
        return Ok(None);
    };
    let (wanted, theorem, guard) = match outer {
        Outer::Sine => (Named::Arcsin, "Cedar.Rules.sinArcsin", None),
        Outer::Cosine => (Named::Arccos, "Cedar.Rules.cosArccos", None),
        Outer::Tangent => (Named::Arctan, "Cedar.Rules.tanArctan", Some(1)),
        Outer::HyperbolicSine => (Named::Arsinh, "Cedar.Rules.sinhArsinh", None),
        Outer::HyperbolicCosine => (Named::Arcosh, "Cedar.Rules.coshArcosh", None),
        Outer::HyperbolicTangent => (Named::Artanh, "Cedar.Rules.tanhArtanh", Some(-1)),
    };
    if inner != wanted {
        return Ok(None);
    }
    construction.cite(theorem);
    if let Some(sign) = guard {
        let requirement = one_plus_square(ctx, z, sign)?;
        let what = if sign > 0 {
            "arctan is undefined at ±i"
        } else {
            "artanh is undefined at ±1"
        };
        require_nonzero(construction, requirement, what)?;
    }
    Ok(Some(z))
}
