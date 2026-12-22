//! Fixed-parameter derivatives and domain requirements for the gamma family.
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, StandardDomain,
};

use super::{Differentiator, named::Named};

fn member(ctx: &Ctx<'_>, arg: Expr, set: &'static str) -> Result<Expr, Error> {
    let id = ctx.registry().function(set).ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            format!("the set {set} is not registered"),
        )
    })?;
    ctx.construct_builtin(B::Element, &[arg, ctx.construct(id, &[])?])
}

/// Guards for the analytic argument domain. These also suffice when a
/// differentiation drops a constant term (which needs to be defined).
pub(super) fn conditions(
    ctx: &Ctx<'_>,
    z: Expr,
    a: Expr,
    out: &mut Vec<Expr>,
) -> Result<(), Error> {
    let af = ctx.facts(a)?;
    let integral = af
        .domain
        .standard
        .contains(StandardDomain::INTEGERS | StandardDomain::NATURALS);
    let positive = af.bits.contains(FactBits::POSITIVE);
    let nonpositive = af
        .bits
        .contains(FactBits::NEGATIVE | FactBits::ZERO | FactBits::NONPOSITIVE);
    let continued = integral && nonpositive;
    let cannot_continue = positive;
    if !ctx.facts(z)?.bits.contains(FactBits::POSITIVE) {
        let zero = ctx.integer(Integer::ZERO)?;
        let nonzero = || ctx.construct_builtin(B::NotEqual, &[z, zero]);
        if continued {
            if !ctx
                .facts(z)?
                .bits
                .contains(FactBits::NONZERO | FactBits::NEGATIVE)
            {
                out.push(nonzero()?);
            }
        } else {
            let slit = ctx.construct_builtin(B::Not, &[member(ctx, z, "NonpositiveReals")?])?;
            if cannot_continue {
                out.push(slit);
            } else {
                let integers = member(ctx, a, "Integers")?;
                let shape_sign = member(ctx, a, "NonpositiveReals")?;
                let remove_cut =
                    ctx.construct_builtin(B::And, &[integers, shape_sign, nonzero()?])?;
                out.push(ctx.construct_builtin(B::Or, &[slit, remove_cut])?);
            }
        }
    }
    Ok(())
}

impl Differentiator<'_, '_> {
    pub(super) fn parameterized_integral(
        &mut self,
        e: Expr,
        function: Named,
        z: Expr,
        shape: Expr,
    ) -> Result<Expr, Error> {
        if self.mentions(shape)? {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "expression".into(),
                },
                "this derivative requires a fixed shape or order",
            ));
        }
        let ctx = self.ctx;
        let dz = self.node(z)?;
        if dz == self.zero {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let mut guards = Vec::new();
        conditions(ctx, z, shape, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let shape_down = ctx.add(shape, minus_one)?;
        self.cite("Verin.Rules.derivativeGeneralizedExponentialIntegral");
        self.multiply(&[minus_one, function.call(ctx, &[z, shape_down])?, dz])
    }
}
