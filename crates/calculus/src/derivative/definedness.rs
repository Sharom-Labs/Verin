//! Definedness a derivative would lose. Differentiating drops every term
//! of a sum that does not mention the variable; where such a term is
//! undefined (`log(y)` at `y = 0`, `1/h` at `h = 0`), the input is too, so
//! the result keeps that requirement as a guard, as construction does when
//! it cancels (`x/x` is `1  (x ≠ 0)`).
//!
//! The requirements read off a term's syntax: `b ≠ 0` for a power with a
//! negative exponent, `u ≠ 0` for `log(u)`, `cos(u) ≠ 0` for `tan(u)`,
//! `1 + u² ≠ 0` for `arctan(u)`, `1 - u² ≠ 0` for `artanh(u)`,
//! `cosh(u) ≠ 0` for `tanh(u)`, `x² + y² ≠ 0`, `y ∈ ℝ`, and `x ∈ ℝ` for
//! `arctan(x=x, y=y)`, and the guards of guarded parts; omitted where the facts
//! prove them. Ei, Ci, and Chi also require `u ≠ 0`, and the other special
//! functions the domain of their value (see [`super::values`]), which can
//! be larger than that of their derivative. The remaining named functions
//! are total. A power whose exponent's sign is unknown adds nothing (`0^w`
//! is defined for some `w`), so such a result may be defined at a few
//! points where the input is not.
//!
//! A requirement the result states itself (it still contains `1/h`) is not
//! repeated as a guard.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, FunctionId, IdMap, Integer, NodeView,
    StandardDomain, Truth,
};

use super::named::{Named, NamedFunctions, one_plus_square};

/// Requirements collected over one call: each node is read once.
#[derive(Default)]
pub(crate) struct Definedness {
    /// Visited nodes (the value is unused).
    visited: IdMap<Expr, ()>,
    /// The requirements found, in the order found, without repeats.
    requirements: Vec<Expr>,
    seen: IdMap<Expr, ()>,
    named: NamedFunctions,
    pending: Vec<Expr>,
}

impl Definedness {
    /// Adds the requirements of `e` (a dropped term).
    pub(crate) fn add_term(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
        if self.visited.contains_key(&e) {
            return Ok(());
        }
        let mut found = Vec::new();
        let mut walk = Walk {
            visited: &mut self.visited,
            named: &mut self.named,
            found: &mut found,
            stated: false,
        };
        walk.collect(ctx, e, &mut self.pending)?;
        for requirement in found {
            if self.seen.insert(requirement, ()).is_none() {
                self.requirements.push(requirement);
            }
        }
        Ok(())
    }

    /// Adds `conditions` as they are (guards of the input).
    pub(crate) fn add_conditions(&mut self, conditions: &[Expr]) {
        for &condition in conditions {
            if self.seen.insert(condition, ()).is_none() {
                self.requirements.push(condition);
            }
        }
    }

    /// Adds `x ≠ 0`, unless the facts prove it.
    pub(crate) fn require_nonzero(&mut self, ctx: &Ctx<'_>, x: Expr) -> Result<(), Error> {
        let mut found = Vec::new();
        require_nonzero(ctx, x, &mut found)?;
        self.add_conditions(&found);
        Ok(())
    }

    /// The requirements the results do not already state, to attach as
    /// guards.
    pub(crate) fn guards_for(
        mut self,
        ctx: &Ctx<'_>,
        results: &[Expr],
    ) -> Result<Vec<Expr>, Error> {
        if self.requirements.is_empty() {
            return Ok(Vec::new());
        }
        let mut stated = Vec::new();
        let mut visited = IdMap::default();
        let mut walk = Walk {
            visited: &mut visited,
            named: &mut self.named,
            found: &mut stated,
            stated: true,
        };
        let mut pending = Vec::new();
        for &result in results {
            walk.collect(ctx, result, &mut pending)?;
        }
        let stated: IdMap<Expr, ()> = stated.into_iter().map(|c| (c, ())).collect();
        Ok(self
            .requirements
            .into_iter()
            .filter(|requirement| !stated.contains_key(requirement))
            .collect())
    }
}

/// One walk over nodes, appending requirements to `found`.
struct Walk<'a> {
    visited: &'a mut IdMap<Expr, ()>,
    named: &'a mut NamedFunctions,
    found: &'a mut Vec<Expr>,
    /// Whether the nodes belong to a result, which states requirements,
    /// not to a dropped term, whose requirements would be lost.
    stated: bool,
}

impl Walk<'_> {
    /// Appends the requirements of every node under `e` not yet visited.
    fn collect(&mut self, ctx: &Ctx<'_>, e: Expr, pending: &mut Vec<Expr>) -> Result<(), Error> {
        pending.clear();
        pending.push(e);
        while let Some(node) = pending.pop() {
            let view = ctx.view(node)?;
            let arguments = match view {
                // Only the first condition is evaluated for every input;
                // the rest belongs to the branches.
                NodeView::Call {
                    function,
                    arguments,
                } if function == BuiltinFunction::Piecewise.id() => {
                    if self.visited.insert(node, ()).is_none() {
                        pending.push(arguments[1]);
                    }
                    continue;
                }
                NodeView::Call { arguments, .. } if !arguments.is_empty() => arguments,
                NodeView::Guarded { value, conditions } => {
                    if self.visited.insert(node, ()).is_none() {
                        self.found.extend_from_slice(conditions);
                        pending.push(value);
                    }
                    continue;
                }
                _ => continue,
            };
            if self.visited.insert(node, ()).is_some() {
                continue;
            }
            ctx.check()?;
            let NodeView::Call { function, .. } = view else {
                continue;
            };
            self.call(ctx, function, arguments)?;
            pending.extend_from_slice(arguments);
        }
        Ok(())
    }

    /// The requirements of one call itself.
    fn call(
        &mut self,
        ctx: &Ctx<'_>,
        function: FunctionId,
        arguments: &[Expr],
    ) -> Result<(), Error> {
        let found = &mut *self.found;
        if function == BuiltinFunction::Add.id() || function == BuiltinFunction::Multiply.id() {
            return Ok(());
        }
        if function == BuiltinFunction::Power.id() {
            let exponent = ctx.facts(arguments[1])?.bits;
            if exponent.contains(FactBits::NEGATIVE) {
                require_nonzero(ctx, arguments[0], found)?;
            }
            return Ok(());
        }
        if function == BuiltinFunction::Log.id() {
            return require_nonzero(ctx, arguments[0], found);
        }
        if function == BuiltinFunction::Tan.id() {
            let cosine = ctx.construct_builtin(BuiltinFunction::Cos, arguments)?;
            return require_nonzero(ctx, cosine, found);
        }
        match self.named.of(ctx, function) {
            Some(
                Named::ExponentialIntegral
                | Named::CosineIntegral
                | Named::HyperbolicCosineIntegral,
            ) => require_nonzero(ctx, arguments[0], found),
            Some(Named::JacobiAmplitude) => {
                super::jacobi_elliptic::conditions(ctx, arguments, found)
            }
            Some(Named::LambertW) => {
                super::lambert_lerch::conditions(ctx, Named::LambertW, arguments, found)
            }
            Some(
                named @ (Named::GeneralizedExponentialIntegral
                | Named::GammaLower
                | Named::GammaUpper
                | Named::LogarithmicIntegral
                | Named::Polylog
                | Named::Lerch
                | Named::BesselJ
                | Named::BesselI
                | Named::EllipticFirst
                | Named::EllipticSecond
                | Named::EllipticThird
                | Named::JacobiSn
                | Named::JacobiCn
                | Named::JacobiDn),
            ) => {
                if !self.stated {
                    let mut needed = Vec::new();
                    super::values::conditions(ctx, named, arguments, &mut needed)?;
                    return keep_open(ctx, needed, found);
                }
                // The derivative rules of these three families hold
                // wherever the values in their results do, so the chart
                // they require is stated too.
                match named {
                    Named::BesselJ | Named::BesselI => {
                        super::bessel::conditions(ctx, named, arguments, found)?;
                    }
                    Named::EllipticFirst | Named::EllipticSecond | Named::EllipticThird => {
                        super::elliptic::value_conditions(ctx, named, arguments, found)?;
                    }
                    Named::JacobiSn | Named::JacobiCn | Named::JacobiDn => {
                        super::jacobi_elliptic::conditions(ctx, arguments, found)?;
                    }
                    _ => {}
                }
                super::values::conditions(ctx, named, arguments, found)
            }
            Some(
                named @ (Named::BesselY
                | Named::BesselK
                | Named::HankelFirst
                | Named::HankelSecond
                | Named::SphericalJ
                | Named::SphericalY),
            ) => super::bessel::conditions(ctx, named, arguments, found),
            Some(named @ (Named::Beta | Named::BetaIncomplete | Named::BetaRegularized)) => {
                super::beta::value_conditions(ctx, named, arguments, found)
            }
            Some(named @ (Named::GammaFunction | Named::LogGamma | Named::Polygamma)) => {
                super::complete_gamma::conditions(ctx, named, arguments, found)
            }
            Some(named @ (Named::Hypergeometric | Named::AppellF1)) => {
                let mut needed = Vec::new();
                super::hypergeometric::conditions(ctx, named, arguments, &mut needed)?;
                if self.stated {
                    found.append(&mut needed);
                    return Ok(());
                }
                keep_open(ctx, needed, found)
            }
            Some(Named::ZetaFunction) => {
                super::zeta_polylog::conditions(ctx, Named::ZetaFunction, arguments, found)
            }
            Some(Named::Arctan) => {
                require_nonzero(ctx, one_plus_square(ctx, arguments[0], 1)?, found)
            }
            Some(Named::Artanh) => {
                require_nonzero(ctx, one_plus_square(ctx, arguments[0], -1)?, found)
            }
            Some(Named::Tanh) => {
                let cosh = Named::Cosh.call(ctx, arguments)?;
                require_nonzero(ctx, cosh, found)
            }
            Some(Named::ArctanXY) => {
                let two = ctx.integer(Integer::from_i64(2))?;
                let (y, x) = (arguments[0], arguments[1]);
                let squares = ctx.add(ctx.power(x, two)?, ctx.power(y, two)?)?;
                require_nonzero(ctx, squares, found)?;
                require_real(ctx, y, found)?;
                require_real(ctx, x, found)
            }
            _ => Ok(()),
        }
    }
}

/// Appends the conditions that the facts do not prove.
fn keep_open(ctx: &Ctx<'_>, conditions: Vec<Expr>, found: &mut Vec<Expr>) -> Result<(), Error> {
    for condition in conditions {
        if verin_core_functions::decide(ctx, condition)? != Truth::True {
            found.push(condition);
        }
    }
    Ok(())
}

/// `x ∈ ℝ`, unless the facts prove it.
fn require_real(ctx: &Ctx<'_>, x: Expr, found: &mut Vec<Expr>) -> Result<(), Error> {
    if ctx
        .facts(x)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
    {
        return Ok(());
    }
    let reals = ctx.registry().function("Reals").ok_or_else(|| {
        Error::new(
            verin_kernel::ErrorKind::Internal,
            "internal error: the set 'Reals' is not registered; please report this bug",
        )
    })?;
    let reals = ctx.construct(reals, &[])?;
    found.push(ctx.construct_builtin(BuiltinFunction::Element, &[x, reals])?);
    Ok(())
}

/// `x ≠ 0`, unless the facts prove it.
pub(super) fn require_nonzero(ctx: &Ctx<'_>, x: Expr, found: &mut Vec<Expr>) -> Result<(), Error> {
    let bits = ctx.facts(x)?.bits;
    let nonzero = FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE;
    if bits.0 & nonzero != 0 {
        return Ok(());
    }
    let zero = ctx.integer(Integer::ZERO)?;
    found.push(ctx.construct_builtin(BuiltinFunction::NotEqual, &[x, zero])?);
    Ok(())
}
