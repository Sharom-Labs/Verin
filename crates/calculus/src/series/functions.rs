//! The elementary functions of a series. Each splits its argument
//! `u = u₀ + w` into the value at the point and a part `w → 0`, takes the
//! function's value at `u₀` by ordinary construction (`exp(0)` is `1`,
//! `sin(b)` stays `sin(b)`), and applies a recurrence to `w`:
//!
//! | Function | Series |
//! |---|---|
//! | `exp(u)` | `exp(u₀)·exp(w)` |
//! | `log(u)`, `u = c₀·t^v·(1 + r)` | `log(c₀) + v·log t + log(1 + r)` (see [`super::branches`]) |
//! | `sin(u)`, `cos(u)` | `sin(u₀)·C + cos(u₀)·S`, `cos(u₀)·C - sin(u₀)·S` with `(S, C) = (sin w, cos w)` |
//! | `tan(u)` | `sin(u)/cos(u)` |
//! | `sinh`, `cosh`, `tanh` | the same with the hyperbolic pair |
//! | `arcsin`, `arccos`, `arctan`, `arsinh`, `arcosh`, `artanh` | `f(u₀) + ∫ f′(u)·u′ dt` |
//!
//! The inverse functions are integrated from their derivatives, so their
//! expansions at branch points (`arccos(1 - x)` at `0` is a Puiseux
//! series in `√x`) come from the power rule's branch handling.

use verin_kernel::{
    BuiltinFunction, Error, ErrorKind, Expr, FunctionId, Integer, NodeView, Rational,
};

use super::argument::{settled, unknown_constant};
use super::branches::OnCut;
use super::coefficient::Coefficient;
use super::expand::Expander;
use super::recurrences;
use super::truncated::{Bound, Series};
use crate::derivative::named::Named;

impl Expander<'_, '_> {
    pub(crate) fn function(
        &mut self,
        e: Expr,
        function: FunctionId,
        arguments: &[Expr],
        bound: Bound,
    ) -> Result<Series, Error> {
        let is = |builtin: BuiltinFunction| function == builtin.id();
        if is(BuiltinFunction::Exp) {
            let u = self.through_constant(arguments[0], bound)?;
            return self.exponential(u, bound);
        }
        if is(BuiltinFunction::Log) {
            return self.logarithm_of(arguments[0], bound);
        }
        if is(BuiltinFunction::Sin) || is(BuiltinFunction::Cos) || is(BuiltinFunction::Tan) {
            let u = self.through_constant(arguments[0], bound)?;
            let (sine, cosine) = self.sine_cosine(u, bound, false)?;
            if is(BuiltinFunction::Sin) {
                return Ok(sine);
            }
            if is(BuiltinFunction::Cos) {
                return Ok(cosine);
            }
            return self.quotient(&sine, &cosine, bound);
        }
        let Some(named) = self.named.of(self.ctx, function) else {
            return Err(self.no_rule(e));
        };
        match named {
            Named::Sinh | Named::Cosh | Named::Tanh => {
                let u = self.through_constant(arguments[0], bound)?;
                let (sine, cosine) = self.sine_cosine(u, bound, true)?;
                match named {
                    Named::Sinh => Ok(sine),
                    Named::Cosh => Ok(cosine),
                    _ => self.quotient(&sine, &cosine, bound),
                }
            }
            Named::ErrorFunction
            | Named::ComplementaryErrorFunction
            | Named::ImaginaryErrorFunction => {
                self.error_function_series(named, arguments[0], bound)
            }
            Named::GammaFunction | Named::LogGamma | Named::Polygamma => {
                self.complete_gamma_series(e, named, arguments, bound)
            }
            Named::GammaLower | Named::GammaUpper => {
                self.incomplete_gamma_series(e, named, arguments, bound)
            }
            Named::AiryAi | Named::AiryBi => self.airy_series(e, named, arguments[0], bound),
            Named::BesselJ
            | Named::BesselI
            | Named::BesselY
            | Named::BesselK
            | Named::HankelFirst
            | Named::HankelSecond
            | Named::SphericalJ
            | Named::SphericalY => {
                self.cylindrical_series(e, named, arguments[0], arguments[1], bound)
            }
            Named::EllipticFirst | Named::EllipticSecond | Named::EllipticThird => {
                self.elliptic_origin_series(e, named, arguments, bound)
            }
            Named::JacobiSn | Named::JacobiCn | Named::JacobiDn | Named::JacobiAmplitude => {
                self.jacobi_series(e, named, arguments[0], arguments[1], bound)
            }
            Named::Polylog => self.polylog_series(e, arguments[0], arguments[1], bound),
            Named::LambertW => self.lambert_series(e, arguments[0], arguments[1], bound),
            Named::Lerch => self.lerch_series(e, arguments, bound),
            Named::ZetaFunction => self.zeta_series(e, arguments, bound),
            Named::Beta => self.complete_beta_series(arguments, bound),
            Named::BetaIncomplete | Named::BetaRegularized => {
                self.beta_endpoint_series(e, named, arguments, bound)
            }
            Named::ExponentialIntegral
            | Named::LogarithmicIntegral
            | Named::SineIntegral
            | Named::HyperbolicSineIntegral
            | Named::CosineIntegral
            | Named::HyperbolicCosineIntegral
            | Named::FresnelSine
            | Named::FresnelCosine => self.integral_origin_series(e, named, arguments[0], bound),
            Named::GeneralizedExponentialIntegral => {
                self.generalized_exponential_integral_series(e, arguments[0], arguments[1], bound)
            }
            Named::Hypergeometric => self.hypergeometric_origin(e, arguments, bound),
            Named::AppellF1 => self.appell_origin(e, arguments, bound),
            Named::ArctanXY => Err(self.no_rule(e)),
            inverse => self.inverse(inverse, arguments[0], bound),
        }
    }

    /// The part of `u` at `t⁰`, for functions defined on all of `ℂ` near
    /// `u₀`. A pole (`u → ∞`) has no power series.
    pub(super) fn constant_part(
        &mut self,
        u: &Series,
        function: &str,
    ) -> Result<Coefficient, Error> {
        if u.valuation().is_some_and(|v| v < 0) {
            return Err(crate::invalid(
                "expression",
                format!(
                    "series_expansion: {function} of an argument that tends to infinity has no Puiseux expansion here (an essential singularity, or an asymptotic expansion that needs exp-log terms, not supported yet)"
                ),
            ));
        }
        if !settled(u) {
            return Err(unknown_constant());
        }
        let u0 = u.at(0);
        if u0.is_symbolic() && self.mentions(self.arithmetic.to_expr(&u0)?)? {
            return Err(crate::invalid(
                "expression",
                format!(
                    "series_expansion: {function} of a log-series with a log term at t⁰ is not supported yet"
                ),
            ));
        }
        Ok(u0)
    }

    pub(super) fn split_constant(
        &mut self,
        mut u: Series,
        function: &str,
    ) -> Result<(Coefficient, Series), Error> {
        let constant = self.constant_part(&u, function)?;
        if !constant.is_zero() {
            // The preceding pole check means this is the first term.
            u.coefficients.remove(0);
            u.start += 1;
            u = u.normalized();
        }
        Ok((constant, u))
    }

    pub(crate) fn exponential(&mut self, u: Series, bound: Bound) -> Result<Series, Error> {
        let (u0, w) = self.split_constant(u, "exp")?;
        let series = recurrences::exp(&self.arithmetic, &w, bound)?;
        if u0.is_zero() {
            return Ok(series);
        }
        let value = self.arithmetic.apply(BuiltinFunction::Exp, &u0)?;
        series.scale(&self.arithmetic, &value)
    }

    fn sine_cosine(
        &mut self,
        u: Series,
        bound: Bound,
        hyperbolic: bool,
    ) -> Result<(Series, Series), Error> {
        let name = if hyperbolic { "sinh" } else { "sin" };
        let (u0, w) = self.split_constant(u, name)?;
        let (s, c) = recurrences::sine_cosine(&self.arithmetic, &w, bound, hyperbolic)?;
        if u0.is_zero() {
            return Ok((s, c));
        }
        let (sine0, cosine0) = if hyperbolic {
            let argument = self.arithmetic.to_expr(&u0)?;
            (
                self.arithmetic
                    .expression(Named::Sinh.call(self.ctx, &[argument])?)?,
                self.arithmetic
                    .expression(Named::Cosh.call(self.ctx, &[argument])?)?,
            )
        } else {
            (
                self.arithmetic.apply(BuiltinFunction::Sin, &u0)?,
                self.arithmetic.apply(BuiltinFunction::Cos, &u0)?,
            )
        };
        let a = &self.arithmetic;
        let sine = Series::add(a, &c.scale(a, &sine0)?, &s.scale(a, &cosine0)?)?;
        let cross = s.scale(a, &sine0)?;
        let cross = if hyperbolic { cross } else { cross.negate(a)? };
        let cosine = Series::add(a, &c.scale(a, &cosine0)?, &cross)?;
        Ok((sine, cosine))
    }

    /// `a / b`.
    pub(crate) fn quotient(
        &mut self,
        a: &Series,
        b: &Series,
        bound: Bound,
    ) -> Result<Series, Error> {
        if b.valuation().is_none() {
            return Err(verin_kernel::Error::new(
                verin_kernel::ErrorKind::PrecisionNotReached,
                "series_expansion could not find the leading term of a denominator",
            ));
        }
        if let Some(result) = super::exponential_basis::quotient(self.arithmetic.ctx, a, b, bound)?
        {
            return Ok(result);
        }
        let shifted = bound.minus(a.valuation().unwrap_or(a.order), a.denominator);
        let inverse = recurrences::reciprocal(&self.arithmetic, b, shifted)?;
        Ok(Series::multiply(&self.arithmetic, a, &inverse)?.truncated_to(bound))
    }

    /// `log(u)` for the expression `u`.
    pub(crate) fn logarithm_of(&mut self, u: Expr, bound: Bound) -> Result<Series, Error> {
        let series = self.with_valuation(u, bound)?;
        if series.is_zero_exactly() {
            return Err(verin_kernel::Error::new(
                verin_kernel::ErrorKind::Undefined { condition: None },
                "series_expansion: log(0) is undefined",
            ));
        }
        // log(c₀ t^v (1 + r)) needs r to the bound: u's relative precision.
        let v = series.start;
        let q = series.denominator;
        let needed = Bound::new(bound.units(q) + v - 1, q);
        let series = if series.meets(needed) || series.is_exact() {
            series
        } else {
            self.expand(u, needed)?
        };
        let (series, cut) = self.resolve_cut(u, series)?;
        self.logarithm(series, bound, cut)
    }

    /// `log` of a series with a known leading term.
    pub(crate) fn logarithm(
        &mut self,
        u: Series,
        bound: Bound,
        cut: OnCut,
    ) -> Result<Series, Error> {
        let v = u.start;
        let c0 = u.coefficients[0].clone();
        // r = u/(c₀ t^v) - 1.
        let inverse_c0 = self.arithmetic.divide(&Coefficient::one(), &c0)?;
        let normalized = u.clone().shifted(-v).scale(&self.arithmetic, &inverse_c0)?;
        let minus_one = Series::constant(Coefficient::integer(-1));
        let r = Series::add(&self.arithmetic, &normalized, &minus_one)?;
        let mut result = recurrences::log_one_plus(&self.arithmetic, &r, bound)?;
        let constant = self.branch_logarithm(&u, cut)?;
        if !constant.is_zero() {
            result = Series::add(&self.arithmetic, &result, &Series::constant(constant))?;
        }
        if v != 0 {
            // A log t coefficient: the log degree bounds coefficients too.
            result.coefficient_logs = result.coefficient_logs.max(1);
        }
        Ok(result.truncated_to(bound))
    }

    /// The inverse branch through zero reverses its forward function in
    /// a neighborhood of zero. This is a germ identity, not a global
    /// simplification: for example arctan(tan(π + t)) is t, not π + t.
    fn local_inverse(
        &mut self,
        named: Named,
        argument: Expr,
        bound: Bound,
    ) -> Result<Option<Series>, Error> {
        let NodeView::Call {
            function,
            arguments: [inner],
        } = self.ctx.view(argument)?
        else {
            return Ok(None);
        };
        let matches = match named {
            Named::Arctan => function == BuiltinFunction::Tan.id(),
            Named::Arcsin => function == BuiltinFunction::Sin.id(),
            Named::Arsinh => self.named.of(self.ctx, function) == Some(Named::Sinh),
            Named::Artanh => self.named.of(self.ctx, function) == Some(Named::Tanh),
            _ => false,
        };
        if !matches {
            return Ok(None);
        }
        let germ = self.expand(*inner, Bound::new(0, 1))?;
        let vanishes = germ.valuation().map_or(germ.order > 0, |v| v > 0);
        if vanishes {
            return self.expand(*inner, bound).map(Some);
        }
        Ok(None)
    }

    /// Integrate the Gaussian chain rule, fixing the constant by the
    /// named value at the expansion point. An essential singularity at
    /// infinity is not a finite Taylor center.
    fn error_function_series(
        &mut self,
        head: Named,
        x: Expr,
        bound: Bound,
    ) -> Result<Series, Error> {
        let ctx = self.ctx;
        let u = self.through_constant(x, bound.plus_integer(1))?;
        let u0 = self.constant_part(&u, head.name())?;
        let at = self.arithmetic.to_expr(&u0)?;
        let constant = self.arithmetic.read(head.call(ctx, &[at])?)?;
        let derivative = recurrences::derivative(&self.arithmetic, &u)?;
        if derivative.is_zero_exactly() {
            return Ok(Series::constant(constant).truncated_to(bound));
        }
        let a = &self.arithmetic;
        let square = Series::multiply(a, &u, &u)?;
        let exponent = if head == Named::ImaginaryErrorFunction {
            square
        } else {
            square.negate(a)?
        };
        let gaussian = self.exponential(exponent, bound.plus_integer(-1))?;
        let integrand = Series::multiply(&self.arithmetic, &gaussian, &derivative)?;
        let pi_id = ctx
            .registry()
            .function("pi")
            .ok_or_else(|| Error::new(ErrorKind::Internal, "pi is not registered"))?;
        let pi = ctx.construct(pi_id, &[])?;
        let root_pi_inverse = ctx.power(pi, ctx.rational(Rational::from_i128_ratio(-1, 2)?)?)?;
        let scalar = if head == Named::ComplementaryErrorFunction {
            -2
        } else {
            2
        };
        let scale = ctx.multiply(ctx.integer(Integer::from_i64(scalar))?, root_pi_inverse)?;
        let integrand = integrand.scale(&self.arithmetic, &self.arithmetic.read(scale)?)?;
        let result = recurrences::integral(&self.arithmetic, &integrand, constant, || {
            Ok(Coefficient::atom(self.place.log_basis(ctx)?))
        })?;
        self.cite(match head {
            Named::ErrorFunction => "Verin.Rules.derivativeErrorFunction",
            Named::ComplementaryErrorFunction => "Verin.Rules.derivativeComplementaryErrorFunction",
            _ => "Verin.Rules.derivativeImaginaryErrorFunction",
        });
        Ok(result.truncated_to(bound))
    }

    /// `f(u) = f(u₀) + ∫ f′(u)·u′ dt` for the inverse functions.
    fn inverse(&mut self, named: Named, argument: Expr, bound: Bound) -> Result<Series, Error> {
        // A short composition does not need a separate branch probe.
        if bound.units(1) >= 16
            && let Some(germ) = self.local_inverse(named, argument, bound)?
        {
            return Ok(germ);
        }
        let name = named.name();
        // The integrand loses no precision beyond u′'s one order; probe for
        // u's leading behavior first.
        let u = self.through_constant(argument, bound.plus_integer(1))?;
        let u0 = self.constant_part(&u, name)?;
        let a = &self.arithmetic;
        let one = Series::constant(Coefficient::one());
        let square = Series::multiply(a, &u, &u)?;
        let one_minus_square = Series::add(a, &one, &square.negate(a)?)?;
        let one_plus_square = Series::add(a, &one, &square)?;
        let half = Coefficient::Rational(Rational::new(
            Integer::from_i64(-1),
            Integer::from_i64(2),
            self.ctx.run(),
        )?);
        let integrand_bound = bound.plus_integer(-1);
        let cut = if self.real_along_path(argument)? {
            OnCut::Real
        } else {
            OnCut::Refuse
        };
        // The cut of f is where w ∈ (-∞, 0]; its value at the point decides
        // the guard, as for derivatives.
        let derivative = recurrences::derivative(&self.arithmetic, &u)?;
        let integrand = match named {
            Named::Arcsin | Named::Arccos => {
                self.cut_of_function(&one_minus_square, name, cut)?;
                let root = self.power_of_series(one_minus_square, &half, integrand_bound, cut)?;
                let root = if named == Named::Arccos {
                    root.negate(&self.arithmetic)?
                } else {
                    root
                };
                Series::multiply(&self.arithmetic, &root, &derivative)?
            }
            Named::Arsinh => {
                self.cut_of_function(&one_plus_square, name, cut)?;
                let root = self.power_of_series(one_plus_square, &half, integrand_bound, cut)?;
                Series::multiply(&self.arithmetic, &root, &derivative)?
            }
            Named::Arctan | Named::Artanh => {
                let w = if named == Named::Arctan {
                    one_plus_square
                } else {
                    one_minus_square
                };
                if w.valuation().is_none_or(|v| v > 0) {
                    return Err(crate::invalid(
                        "expression",
                        format!(
                            "series_expansion: {name} at a logarithmic branch point of its argument is not supported yet"
                        ),
                    ));
                }
                self.cut_of_function(&w, name, cut)?;
                self.quotient(&derivative, &w, integrand_bound)?
            }
            Named::Arcosh => {
                let shifted = |c: i64, a: &super::coefficient::Arithmetic<'_, '_>| {
                    Series::add(a, &u, &Series::constant(Coefficient::integer(c)))
                };
                let minus = shifted(-1, &self.arithmetic)?;
                let plus = shifted(1, &self.arithmetic)?;
                self.cut_of_function(&minus, name, cut)?;
                let first = self.power_of_series(plus, &half, integrand_bound, cut)?;
                let second = self.power_of_series(minus, &half, integrand_bound, cut)?;
                let root = Series::multiply(&self.arithmetic, &first, &second)?;
                Series::multiply(&self.arithmetic, &root, &derivative)?
            }
            _ => unreachable!("inverse functions only"),
        };
        let argument0 = self.arithmetic.to_expr(&u0)?;
        let constant = self
            .arithmetic
            .expression(named.call(self.ctx, &[argument0])?)?;
        let ctx = self.ctx;
        let place = self.place;
        let log_value = match self.log_value {
            Some(_) => Some(self.log_basis()?),
            None => None,
        };
        let result =
            recurrences::integral(
                &self.arithmetic,
                &integrand,
                constant,
                || match &log_value {
                    Some(value) => Ok(value.clone()),
                    None => Ok(Coefficient::atom(place.log_basis(ctx)?)),
                },
            )?;
        Ok(result.truncated_to(bound))
    }

    /// `b^(-1/2)` of a series (not an expression): probes nothing.
    fn power_of_series(
        &mut self,
        b: Series,
        half: &Coefficient,
        bound: Bound,
        cut: OnCut,
    ) -> Result<Series, Error> {
        if b.valuation().is_none() {
            return Err(verin_kernel::Error::new(
                verin_kernel::ErrorKind::PrecisionNotReached,
                "series_expansion could not find the leading term of the argument of a root",
            ));
        }
        self.rational_power(b, half, -1, 2, bound, cut)
    }
}
