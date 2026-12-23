//! Argument and shape derivatives and domain requirements for incomplete gamma.
use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, FactBits, Integer, StandardDomain,
};

use super::{Differentiator, named::Named};

pub(super) fn member(ctx: &Ctx<'_>, arg: Expr, set: &'static str) -> Result<Expr, Error> {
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
    function: Named,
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
    let en = function == Named::GeneralizedExponentialIntegral;
    let continued = integral && if en { nonpositive } else { positive };
    let cannot_continue = if en { positive } else { nonpositive };
    if !ctx.facts(z)?.bits.contains(FactBits::POSITIVE) {
        let zero = ctx.integer(Integer::ZERO)?;
        let nonzero = || ctx.construct_builtin(B::NotEqual, &[z, zero]);
        if continued {
            if en
                && !ctx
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
                let shape_sign = member(
                    ctx,
                    a,
                    if en {
                        "NonpositiveReals"
                    } else {
                        "PositiveReals"
                    },
                )?;
                let mut clauses = vec![integers, shape_sign];
                if en {
                    clauses.push(nonzero()?);
                }
                let remove_cut = ctx.construct_builtin(B::And, &clauses)?;
                out.push(ctx.construct_builtin(B::Or, &[slit, remove_cut])?);
            }
        }
    }
    if function == Named::GammaLower && !positive {
        let integer = member(ctx, a, "Integers")?;
        let nonpositive = member(ctx, a, "NonpositiveReals")?;
        let pole = ctx.construct_builtin(B::And, &[integer, nonpositive])?;
        out.push(ctx.construct_builtin(B::Not, &[pole])?);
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
        let shape_term = if self.mentions(shape)? {
            Some(if function == Named::GeneralizedExponentialIntegral {
                self.generalized_exponential_order_partial(e, z, shape)?
            } else {
                self.gamma_shape_partial(function, z, shape)?
            })
        } else {
            None
        };
        let ctx = self.ctx;
        let dz = self.argument(z)?;
        if dz == self.zero {
            if let Some(term) = shape_term {
                return Ok(term);
            }
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let mut guards = Vec::new();
        conditions(ctx, function, z, shape, &mut guards)?;
        self.definedness.add_conditions(&guards);
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        let shape_down = ctx.add(shape, minus_one)?;
        let argument_term = if function == Named::GeneralizedExponentialIntegral {
            self.cite("Verin.Rules.derivativeGeneralizedExponentialIntegral");
            self.multiply(&[minus_one, function.call(ctx, &[z, shape_down])?, dz])?
        } else {
            let power = ctx.power(z, shape_down)?;
            let exp = ctx.construct_builtin(B::Exp, &[ctx.multiply(minus_one, z)?])?;
            if function == Named::GammaUpper {
                self.cite("Verin.Rules.derivativeGammaUpper");
                self.multiply(&[minus_one, power, exp, dz])?
            } else {
                self.cite("Verin.Rules.derivativeGammaLower");
                self.multiply(&[power, exp, dz])?
            }
        };
        match shape_term {
            Some(term) => ctx.add(argument_term, term),
            None => Ok(argument_term),
        }
    }

    /// Differentiate E_s(z) = z^(s−1) Γ(1−s,z) in the order only.
    /// The gamma shape derivative supplies the guard for the common slit.
    fn generalized_exponential_order_partial(
        &mut self,
        e: Expr,
        z: Expr,
        order: Expr,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let ds = self.node(order)?;
        if ds == self.zero {
            return Ok(self.zero);
        }
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let shape = ctx.add(self.one, ctx.multiply(minus, order)?)?;
        let gamma_term = self.gamma_shape_partial(Named::GammaUpper, z, shape)?;
        let log = ctx.construct_builtin(B::Log, &[z])?;
        let exponent = ctx.add(order, minus)?;
        let log_term = self.multiply(&[ds, log, e])?;
        ctx.add(log_term, ctx.multiply(ctx.power(z, exponent)?, gamma_term)?)
    }

    /// On the slit plane and away from the lower shape poles, differentiate
    /// the locally uniformly convergent series
    /// `z^a sum_k (-z)^k/(k! (a+k))`. The square in the denominator of
    /// its shape derivative gives the two equal upper and lower parameters.
    fn gamma_shape_partial(&mut self, function: Named, z: Expr, a: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let da = self.node(a)?;
        let mut guards = Vec::new();
        // A discrete integer shape can remove the cut in z, but that
        // continuation does not include a neighborhood in the shape.
        if !ctx.facts(z)?.bits.contains(FactBits::POSITIVE) {
            guards.push(ctx.construct_builtin(B::Not, &[member(ctx, z, "NonpositiveReals")?])?);
        }
        if function == Named::GammaLower {
            super::complete_gamma::conditions(ctx, Named::GammaFunction, &[a], &mut guards)?;
        }
        self.definedness.add_conditions(&guards);
        if da == self.zero {
            return Ok(self.zero);
        }
        let minus = ctx.integer(Integer::from_i64(-1))?;
        let a_up = ctx.add(a, self.one)?;
        let upper = ctx.construct_builtin(B::Tuple, &[a, a])?;
        let lower = ctx.construct_builtin(B::Tuple, &[a_up, a_up])?;
        let series = Named::Hypergeometric.call(ctx, &[ctx.multiply(minus, z)?, upper, lower])?;
        let inverse_square = ctx.power(a, ctx.integer(Integer::from_i64(-2))?)?;
        let correction = self.multiply(&[minus, ctx.power(z, a)?, inverse_square, series])?;
        let logarithm = ctx.construct_builtin(B::Log, &[z])?;
        let lower_gamma = Named::GammaLower.call(ctx, &[z, a])?;
        let lower_partial = ctx.add(ctx.multiply(logarithm, lower_gamma)?, correction)?;
        let result = if function == Named::GammaLower {
            lower_partial
        } else {
            let gamma = Named::GammaFunction.call(ctx, &[a])?;
            let digamma = Named::Polygamma.call(ctx, &[a, self.zero])?;
            let regular = ctx.add(
                ctx.multiply(gamma, digamma)?,
                ctx.multiply(minus, lower_partial)?,
            )?;
            if ctx.facts(a)?.bits.contains(FactBits::POSITIVE) {
                regular
            } else {
                // The complement formula has a spurious shape singularity.
                // Retain the actual analytic partial there, without exposing
                // a new function or evaluating the two separate poles.
                let integral = member(ctx, a, "Integers")?;
                let nonpositive = member(ctx, a, "NonpositiveReals")?;
                let pole = ctx.construct_builtin(B::And, &[integral, nonpositive])?;
                let head = ctx.registry().function(function.name()).ok_or_else(|| {
                    Error::new(ErrorKind::Internal, "gamma_upper is not registered")
                })?;
                let partial = verin_sets::derivative_of::build(ctx, ctx.function_value(head)?, 2)?;
                let removable = ctx.apply(partial, &[z, a])?;
                ctx.construct_builtin(
                    B::Piecewise,
                    &[
                        removable,
                        pole,
                        regular,
                        ctx.construct_builtin(B::True, &[])?,
                    ],
                )?
            }
        };
        self.multiply(&[result, da])
    }
}
