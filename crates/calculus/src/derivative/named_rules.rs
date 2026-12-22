//! The chain rules of the named elementary functions.
//!
//! | Input | Derivative |
//! |---|---|
//! | `arcsin(u)` | `(1 - u²)^(-1/2) · u′` |
//! | `arccos(u)` | `-(1 - u²)^(-1/2) · u′` |
//! | `arctan(u)` | `(1 + u²)^-1 · u′` |
//! | `arctan(x=x, y=y)` | `(x · y′ - y · x′) · (x² + y²)^-1` |
//! | `sinh(u)` | `cosh(u) · u′` |
//! | `cosh(u)` | `sinh(u) · u′` |
//! | `tanh(u)` | `(1 - tanh(u)²) · u′` |
//! | `arsinh(u)` | `(1 + u²)^(-1/2) · u′` |
//! | `arcosh(u)` | `(u + 1)^(-1/2) · (u - 1)^(-1/2) · u′` |
//! | `artanh(u)` | `(1 - u²)^-1 · u′` |
//!
//! `arcosh` keeps two roots: `(u² - 1)^(-1/2)` differs in sign where
//! `Re u < 0` (at `u = -2` the principal value of `arcosh` has derivative
//! `-1/√3`). Each inverse function and `arctan_xy` holds off its cut only, a
//! guard (see [`super::cuts`]).

use verin_kernel::{BuiltinFunction as B, Error, ErrorKind, Expr, Integer, Rational};

use super::Differentiator;
use super::named::{Named, one_plus_square};

impl Differentiator<'_, '_> {
    /// `b^(-1/2)`.
    fn reciprocal_root(&self, b: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let half = Rational::new(Integer::from_i64(-1), Integer::from_i64(2), ctx.run())?;
        ctx.power(b, ctx.rational(half)?)
    }

    fn reciprocal(&self, b: Expr) -> Result<Expr, Error> {
        self.ctx.power(b, self.ctx.integer(Integer::from_i64(-1))?)
    }

    /// `f(arguments)` (the node `e`) by the chain rule.
    pub(super) fn named(
        &mut self,
        e: Expr,
        function: Named,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let u = arguments[0];
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        // The factors of `f′(u)`.
        let outer = match function {
            Named::LambertW | Named::Lerch => return self.lambert_or_lerch(function, arguments),
            Named::JacobiSn | Named::JacobiCn | Named::JacobiDn | Named::JacobiAmplitude => {
                return self.jacobi_elliptic(function, arguments);
            }
            Named::EllipticFirst | Named::EllipticSecond | Named::EllipticThird => {
                return self.elliptic(function, arguments);
            }
            Named::AiryAi | Named::AiryBi => return self.airy(function, arguments[0]),
            Named::BesselJ
            | Named::BesselY
            | Named::BesselI
            | Named::BesselK
            | Named::HankelFirst
            | Named::HankelSecond
            | Named::SphericalJ
            | Named::SphericalY => {
                return self.cylindrical(function, arguments);
            }
            Named::Beta | Named::BetaIncomplete | Named::BetaRegularized => {
                return self.beta(function, arguments);
            }
            Named::GammaFunction | Named::LogGamma | Named::Polygamma => {
                return self.complete_gamma(function, arguments);
            }
            Named::Hypergeometric | Named::AppellF1 => {
                return self.hypergeometric(function, arguments);
            }
            Named::Polylog | Named::ZetaFunction => {
                return self.zeta_or_polylog(function, arguments);
            }
            Named::GeneralizedExponentialIntegral | Named::GammaLower | Named::GammaUpper => {
                return self.parameterized_integral(e, function, u, arguments[1]);
            }
            Named::ExponentialIntegral | Named::LogarithmicIntegral => {
                return self.exponential_or_logarithmic_integral(e, function, u);
            }
            Named::SineIntegral
            | Named::CosineIntegral
            | Named::HyperbolicSineIntegral
            | Named::HyperbolicCosineIntegral => {
                return self.trigonometric_integral(e, function, u);
            }
            Named::FresnelSine | Named::FresnelCosine => {
                let pi = ctx
                    .registry()
                    .function("pi")
                    .ok_or_else(|| Error::new(ErrorKind::Internal, "pi is not registered"))?;
                let two = ctx.integer(Integer::from_i64(2))?;
                let phase = self.multiply(&[
                    ctx.construct(pi, &[])?,
                    ctx.power(u, two)?,
                    self.reciprocal(two)?,
                ])?;
                let outer = if function == Named::FresnelSine {
                    B::Sin
                } else {
                    B::Cos
                };
                vec![ctx.construct_builtin(outer, &[phase])?]
            }
            Named::ArctanXY => return self.arctan_xy(e, arguments[1], u),
            Named::Arcsin => vec![self.reciprocal_root(one_plus_square(ctx, u, -1)?)?],
            Named::Arccos => vec![
                minus_one,
                self.reciprocal_root(one_plus_square(ctx, u, -1)?)?,
            ],
            Named::Arctan => vec![self.reciprocal(one_plus_square(ctx, u, 1)?)?],
            Named::Sinh => vec![Named::Cosh.call(ctx, &[u])?],
            Named::Cosh => vec![Named::Sinh.call(ctx, &[u])?],
            Named::Tanh => vec![one_plus_square(ctx, e, -1)?],
            Named::Arsinh => vec![self.reciprocal_root(one_plus_square(ctx, u, 1)?)?],
            Named::Arcosh => vec![
                self.reciprocal_root(ctx.add(u, self.one)?)?,
                self.reciprocal_root(ctx.add(u, minus_one)?)?,
            ],
            Named::Artanh => vec![self.reciprocal(one_plus_square(ctx, u, -1)?)?],
            Named::ErrorFunction
            | Named::ComplementaryErrorFunction
            | Named::ImaginaryErrorFunction => {
                let pi = ctx
                    .registry()
                    .function("pi")
                    .ok_or_else(|| Error::new(ErrorKind::Internal, "pi is not registered"))?;
                let pi = ctx.construct(pi, &[])?;
                let two = ctx.integer(Integer::from_i64(2))?;
                let square = ctx.power(u, two)?;
                let exponent = if function == Named::ImaginaryErrorFunction {
                    square
                } else {
                    ctx.multiply(minus_one, square)?
                };
                let scale = if function == Named::ComplementaryErrorFunction {
                    ctx.multiply(minus_one, two)?
                } else {
                    two
                };
                vec![
                    scale,
                    self.reciprocal_root(pi)?,
                    ctx.construct_builtin(B::Exp, &[exponent])?,
                ]
            }
        };
        let inner = self.node(u)?;
        if inner == self.zero {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let cut = match function {
            Named::Arcsin | Named::Arccos | Named::Artanh => Some(one_plus_square(ctx, u, -1)?),
            Named::Arctan | Named::Arsinh => Some(one_plus_square(ctx, u, 1)?),
            Named::Arcosh => Some(ctx.add(u, minus_one)?),
            _ => None,
        };
        let real = match cut {
            Some(w) => self.off_cut(u, w)? == super::cuts::Cut::RealPath,
            None => false,
        };
        self.cite(match function {
            Named::Arcsin if real => "Verin.Rules.derivativeArcsinRealPath",
            Named::Arccos if real => "Verin.Rules.derivativeArccosRealPath",
            Named::Artanh if real => "Verin.Rules.derivativeArtanhRealPath",
            Named::Arcosh if real => "Verin.Rules.derivativeArcoshRealPath",
            Named::Arcsin => "Verin.Rules.derivativeArcsinOffCut",
            Named::Arccos => "Verin.Rules.derivativeArccosOffCut",
            Named::Artanh => "Verin.Rules.derivativeArtanhOffCut",
            Named::Arcosh => "Verin.Rules.derivativeArcoshOffCut",
            // The imaginary-axis cuts never meet a real path.
            Named::Arctan => "Verin.Rules.derivativeArctanOffCut",
            Named::Arsinh => "Verin.Rules.derivativeArsinhOffCut",
            Named::FresnelSine => "Verin.Rules.derivativeFresnelSine",
            Named::FresnelCosine => "Verin.Rules.derivativeFresnelCosine",
            Named::Sinh => "Verin.Rules.derivativeSinh",
            Named::Cosh => "Verin.Rules.derivativeCosh",
            Named::Tanh => "Verin.Rules.derivativeTanh",
            Named::ErrorFunction => "Verin.Rules.derivativeErrorFunction",
            Named::ComplementaryErrorFunction => "Verin.Rules.derivativeComplementaryErrorFunction",
            Named::ImaginaryErrorFunction => "Verin.Rules.derivativeImaginaryErrorFunction",
            Named::GeneralizedExponentialIntegral
            | Named::GammaLower
            | Named::GammaUpper
            | Named::ArctanXY
            | Named::ExponentialIntegral
            | Named::LogarithmicIntegral
            | Named::SineIntegral
            | Named::CosineIntegral
            | Named::HyperbolicSineIntegral
            | Named::LambertW
            | Named::Lerch
            | Named::JacobiSn
            | Named::JacobiCn
            | Named::JacobiDn
            | Named::JacobiAmplitude
            | Named::EllipticFirst
            | Named::EllipticSecond
            | Named::EllipticThird
            | Named::AiryAi
            | Named::AiryBi
            | Named::HankelFirst
            | Named::HankelSecond
            | Named::SphericalJ
            | Named::SphericalY
            | Named::BesselJ
            | Named::BesselY
            | Named::BesselI
            | Named::BesselK
            | Named::Beta
            | Named::BetaIncomplete
            | Named::BetaRegularized
            | Named::GammaFunction
            | Named::LogGamma
            | Named::Polygamma
            | Named::Hypergeometric
            | Named::AppellF1
            | Named::Polylog
            | Named::ZetaFunction
            | Named::HyperbolicCosineIntegral => {
                unreachable!()
            }
        });
        let mut factors = outer;
        factors.push(inner);
        self.multiply(&factors)
    }

    /// `arctan(x=x, y=y)′ = (x·y′ - y·x′)·(x² + y²)^-1`; either argument may
    /// be constant.
    fn arctan_xy(&mut self, e: Expr, y: Expr, x: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let (dy, dx) = (self.argument(y)?, self.argument(x)?);
        let mut terms = Vec::with_capacity(2);
        if dy != self.zero {
            terms.push(self.multiply(&[x, dy])?);
        }
        if dx != self.zero {
            let minus_one = ctx.integer(Integer::from_i64(-1))?;
            terms.push(self.multiply(&[minus_one, y, dx])?);
        }
        if terms.is_empty() {
            self.definedness.add_term(ctx, e)?;
            return Ok(self.zero);
        }
        let two = ctx.integer(Integer::from_i64(2))?;
        let squares = ctx.add(ctx.power(x, two)?, ctx.power(y, two)?)?;
        let numerator = self.add(&terms)?;
        // A zero rate keeps the angle constant along the path, so the path
        // stays on one ray and never meets the jump (`arctan(x=x, y=x)`).
        if numerator != self.zero {
            self.arctan2_cut(y, x)?;
        } else {
            self.cite("Verin.Rules.derivativeArctanXYZeroRate");
        }
        self.multiply(&[numerator, self.reciprocal(squares)?])
    }
}
