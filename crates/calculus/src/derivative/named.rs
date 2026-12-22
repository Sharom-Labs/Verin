//! The named elementary functions (registered by name, not built-ins): the
//! inverse trigonometric functions, `arctan_xy`, and the hyperbolic functions
//! and their inverses. A call is recognized by its function's undecorated
//! name, looked up once per function met in a call (not once per node).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, FunctionId, Integer};

/// A named elementary function with a derivative rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Named {
    Arcsin,
    Arccos,
    Arctan,
    ArctanXY,
    Sinh,
    Cosh,
    Tanh,
    Arsinh,
    Arcosh,
    Artanh,
    ErrorFunction,
    ComplementaryErrorFunction,
    ImaginaryErrorFunction,
    ExponentialIntegral,
    LogarithmicIntegral,
    GeneralizedExponentialIntegral,
    GammaFunction,
    Beta,
    AiryAi,
    AiryBi,
    HankelFirst,
    HankelSecond,
    SphericalJ,
    SphericalY,
    BesselJ,
    BesselY,
    BesselI,
    BesselK,
    BetaIncomplete,
    BetaRegularized,
    LogGamma,
    Polygamma,
    GammaLower,
    GammaUpper,
    SineIntegral,
    CosineIntegral,
    HyperbolicSineIntegral,
    HyperbolicCosineIntegral,
    FresnelSine,
    FresnelCosine,
    LambertW,
    Lerch,
    JacobiSn,
    JacobiCn,
    JacobiDn,
    JacobiAmplitude,
    EllipticFirst,
    EllipticSecond,
    EllipticThird,
    Hypergeometric,
    AppellF1,
    Polylog,
    ZetaFunction,
}

const NAMES: &[(&str, Named)] = &[
    ("arcsin", Named::Arcsin),
    ("arccos", Named::Arccos),
    ("arctan", Named::Arctan),
    ("arctan_xy", Named::ArctanXY),
    ("sinh", Named::Sinh),
    ("cosh", Named::Cosh),
    ("tanh", Named::Tanh),
    ("arsinh", Named::Arsinh),
    ("arcosh", Named::Arcosh),
    ("artanh", Named::Artanh),
    ("error_function", Named::ErrorFunction),
    (
        "complementary_error_function",
        Named::ComplementaryErrorFunction,
    ),
    ("imaginary_error_function", Named::ImaginaryErrorFunction),
    ("exponential_integral", Named::ExponentialIntegral),
    ("logarithmic_integral", Named::LogarithmicIntegral),
    ("gamma_function", Named::GammaFunction),
    ("beta_function", Named::Beta),
    ("airy_ai", Named::AiryAi),
    ("airy_bi", Named::AiryBi),
    ("hankel_first_kind", Named::HankelFirst),
    ("hankel_second_kind", Named::HankelSecond),
    ("spherical_bessel_first_kind", Named::SphericalJ),
    ("spherical_bessel_second_kind", Named::SphericalY),
    ("bessel_first_kind", Named::BesselJ),
    ("bessel_second_kind", Named::BesselY),
    ("modified_bessel_first_kind", Named::BesselI),
    ("modified_bessel_second_kind", Named::BesselK),
    ("beta_incomplete", Named::BetaIncomplete),
    ("beta_incomplete_regularized", Named::BetaRegularized),
    ("log_gamma", Named::LogGamma),
    ("polygamma", Named::Polygamma),
    ("gamma_lower", Named::GammaLower),
    ("gamma_upper", Named::GammaUpper),
    (
        "generalized_exponential_integral",
        Named::GeneralizedExponentialIntegral,
    ),
    ("sine_integral", Named::SineIntegral),
    ("cosine_integral", Named::CosineIntegral),
    ("hyperbolic_sine_integral", Named::HyperbolicSineIntegral),
    (
        "hyperbolic_cosine_integral",
        Named::HyperbolicCosineIntegral,
    ),
    ("fresnel_sine", Named::FresnelSine),
    ("fresnel_cosine", Named::FresnelCosine),
    ("lambert_w", Named::LambertW),
    ("lerch_transcendent", Named::Lerch),
    ("jacobi_sn", Named::JacobiSn),
    ("jacobi_cn", Named::JacobiCn),
    ("jacobi_dn", Named::JacobiDn),
    ("jacobi_amplitude", Named::JacobiAmplitude),
    ("elliptic_integral_first_kind", Named::EllipticFirst),
    ("elliptic_integral_second_kind", Named::EllipticSecond),
    ("elliptic_integral_third_kind", Named::EllipticThird),
    ("hypergeometric", Named::Hypergeometric),
    ("appell_f1", Named::AppellF1),
    ("polylog", Named::Polylog),
    ("zeta_function", Named::ZetaFunction),
];

impl Named {
    pub(crate) fn name(self) -> &'static str {
        NAMES
            .iter()
            .find(|(_, named)| *named == self)
            .map_or("", |(name, _)| name)
    }

    /// The call `self(arguments)`, by ordinary construction.
    pub(crate) fn call(self, ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
        let function = ctx.registry().function(self.name()).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!(
                    "internal error: the function '{}' is not registered; please report this bug",
                    self.name()
                ),
            )
        })?;
        ctx.construct(function, arguments)
    }
}

/// Which functions met so far are named ones: each function's descriptor
/// is read once.
#[derive(Default)]
pub(crate) struct NamedFunctions {
    known: Vec<(FunctionId, Option<Named>)>,
}

impl NamedFunctions {
    pub(crate) fn of(&mut self, ctx: &Ctx<'_>, function: FunctionId) -> Option<Named> {
        if let Some(&(_, named)) = self.known.iter().find(|(id, _)| *id == function) {
            return named;
        }
        let named = ctx
            .registry()
            .function_descriptor(function)
            .filter(|descriptor| descriptor.decorations.is_empty())
            .and_then(|descriptor| {
                NAMES
                    .iter()
                    .find(|(name, _)| *name == descriptor.name)
                    .map(|&(_, named)| named)
            });
        self.known.push((function, named));
        named
    }
}

/// `1 + sign·u²`.
pub(crate) fn one_plus_square(ctx: &Ctx<'_>, u: Expr, sign: i64) -> Result<Expr, Error> {
    let square = ctx.power(u, ctx.integer(Integer::from_i64(2))?)?;
    let signed = ctx.multiply(ctx.integer(Integer::from_i64(sign))?, square)?;
    ctx.add(ctx.integer(Integer::ONE)?, signed)
}
