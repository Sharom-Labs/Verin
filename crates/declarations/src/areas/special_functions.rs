use crate::*;

const SCALAR: &[Parameter] = &[Parameter::required(
    "z",
    Type::Expression,
    "A real or complex scalar.",
)];

const fn unary(name: &'static str, documentation: &'static str) -> Operation {
    Operation {
        name,
        area: Area::SpecialFunctions,
        style: CallStyle::MathFunction,
        parameters: SCALAR,
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Builds the function call; construction itself asserts no value.",
        },
        certificate: Certification::None {
            reason: "Construction is not a verification claim.",
        },
        documentation,
    }
}

const BESSEL: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "A real or complex scalar argument."),
    Parameter::required_keyword(
        "order",
        Type::Expression,
        "The order of the Bessel function.",
    ),
];

const AIRY: &[Parameter] = &[BESSEL[0]];

const BETA: &[Parameter] = &[
    Parameter::required("a", Type::Expression, "The first beta parameter."),
    Parameter::required("b", Type::Expression, "The second beta parameter."),
];

const INCOMPLETE_BETA: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "The upper integration endpoint."),
    Parameter::required_keyword("alpha", Type::Expression, "The first beta shape."),
    Parameter::required_keyword("beta", Type::Expression, "The second beta shape."),
];

const EXPONENTIAL: &[Parameter] = &[
    SCALAR[0],
    Parameter::required_keyword(
        "order",
        Type::Expression,
        "The order n of the exponential integral Eₙ.",
    ),
];

const INCOMPLETE_GAMMA: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "A real or complex scalar argument."),
    Parameter::required_keyword(
        "s",
        Type::Expression,
        "The shape s of the incomplete gamma function.",
    ),
];

const POLYGAMMA: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "A real or complex scalar argument."),
    Parameter::required_keyword(
        "order",
        Type::Expression,
        "A nonnegative integer; zero is digamma.",
    ),
];

const LERCH: &[Parameter] = &[
    SCALAR[0],
    Parameter::required_keyword(
        "s",
        Type::Expression,
        "The exponent in the defining series.",
    ),
    Parameter::required_keyword("a", Type::Expression, "The shift in the defining series."),
];

const POLYLOG: &[Parameter] = &[
    SCALAR[0],
    Parameter::required_keyword("order", Type::Expression, "The order of the polylogarithm."),
];

const ZETA: &[Parameter] = &[
    Parameter::required("s", Type::Expression, "The complex argument of zeta."),
    Parameter::keyword(
        "a",
        Type::Optional(&Type::Expression),
        DefaultValue::Nothing,
        "The Hurwitz shift, with positive real part. Omit it for Riemann zeta.",
    ),
];

const ELLIPTIC: &[Parameter] = &[
    Parameter::option(
        "phi",
        Type::Optional(&Type::Expression),
        DefaultValue::Nothing,
        "The amplitude, or omit it for the complete integral.",
    ),
    Parameter::keyword(
        "parameter",
        Type::Optional(&Type::Expression),
        DefaultValue::Nothing,
        "The parameter m. Supply exactly one of parameter and modulus.",
    ),
    Parameter::keyword(
        "modulus",
        Type::Optional(&Type::Expression),
        DefaultValue::Nothing,
        "The modulus k, using parameter k². Supply exactly one of parameter and modulus.",
    ),
];

const DEGREE_ARG: Parameter = Parameter::required_keyword(
    "degree",
    Type::Expression,
    "The nonnegative integer polynomial degree.",
);
const ORDER_ARG: Parameter =
    Parameter::required_keyword("order", Type::Expression, "The integer order.");
const ALPHA_ARG: Parameter =
    Parameter::required_keyword("alpha", Type::Expression, "The first shape parameter.");
const DEGREE: &[Parameter] = &[BESSEL[0], DEGREE_ARG];
const ASSOCIATED: &[Parameter] = &[
    BESSEL[0],
    DEGREE_ARG,
    ORDER_ARG,
    Parameter::required_keyword(
        "condon_shortley_phase",
        Type::Bool,
        "Whether to include the Condon–Shortley phase.",
    ),
];
const LAGUERRE: &[Parameter] = &[
    BESSEL[0],
    DEGREE_ARG,
    Parameter::keyword(
        "alpha",
        Type::Optional(&Type::Expression),
        DefaultValue::Nothing,
        "The shape parameter, zero when omitted.",
    )
    .with_python_default(DefaultValue::Integer(0)),
];
const GEGENBAUER: &[Parameter] = &[BESSEL[0], DEGREE_ARG, ALPHA_ARG];
const JACOBI_POLYNOMIAL: &[Parameter] = &[
    BESSEL[0],
    DEGREE_ARG,
    ALPHA_ARG,
    Parameter::required_keyword("beta", Type::Expression, "The second shape parameter."),
];
const HARMONIC: &[Parameter] = &[
    DEGREE_ARG,
    ORDER_ARG,
    Parameter::required_keyword("polar", Type::Expression, "The polar angle θ in radians."),
    Parameter::required_keyword(
        "azimuth",
        Type::Expression,
        "The azimuth angle φ in radians.",
    ),
];

const JACOBI_ELLIPTIC: &[Parameter] = &[BESSEL[0], ELLIPTIC[1], ELLIPTIC[2]];

const ELLIPTIC_THIRD: &[Parameter] = &[
    ELLIPTIC[0],
    Parameter::required_keyword(
        "characteristic",
        Type::Expression,
        "The characteristic n of the third-kind integral.",
    ),
    ELLIPTIC[1],
    ELLIPTIC[2],
];

const PFQ: &[Parameter] = &[
    SCALAR[0],
    Parameter::required_keyword(
        "upper",
        Type::List(&Type::Expression),
        "The upper parameters of pFq.",
    ),
    Parameter::required_keyword(
        "lower",
        Type::List(&Type::Expression),
        "The lower parameters of pFq.",
    ),
];

const APPELL: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "The first scalar argument."),
    Parameter::required("y", Type::Expression, "The second scalar argument."),
    Parameter::required_keyword("upper", Type::Expression, "The common upper parameter a."),
    Parameter::required_keyword(
        "upper_per_variable",
        Type::List(&Type::Expression),
        "The pair (b₁, b₂) of upper parameters.",
    ),
    Parameter::required_keyword("lower", Type::Expression, "The common lower parameter c."),
];

const fn parameterized(
    name: &'static str,
    parameters: &'static [Parameter],
    documentation: &'static str,
) -> Operation {
    Operation {
        parameters,
        ..unary(name, documentation)
    }
}

pub const OPERATIONS: &[Operation] = &[
    parameterized(
        "chebyshev_first_kind",
        DEGREE,
        "Chebyshev polynomial of the first kind.",
    ),
    parameterized(
        "chebyshev_second_kind",
        DEGREE,
        "Chebyshev polynomial of the second kind.",
    ),
    parameterized(
        "hermite_physicists",
        DEGREE,
        "Physicists’ Hermite polynomial, with H₁(x) = 2x.",
    ),
    parameterized(
        "hermite_probabilists",
        DEGREE,
        "Probabilists’ Hermite polynomial, with He₁(x) = x.",
    ),
    parameterized("legendre", DEGREE, "Legendre polynomial."),
    parameterized(
        "associated_legendre",
        ASSOCIATED,
        "Associated Legendre function with explicit Condon–Shortley phase selection.",
    ),
    parameterized(
        "laguerre",
        LAGUERRE,
        "Generalized Laguerre polynomial, with alpha = 0 for the ordinary normalization.",
    ),
    parameterized("gegenbauer", GEGENBAUER, "Gegenbauer polynomial."),
    parameterized(
        "jacobi_polynomial",
        JACOBI_POLYNOMIAL,
        "Jacobi polynomial, including degenerate shape parameters.",
    ),
    parameterized(
        "spherical_harmonic",
        HARMONIC,
        "Spherical harmonic with the Condon–Shortley phase.",
    ),
    parameterized(
        "bernoulli_polynomial",
        DEGREE,
        "Bernoulli polynomial, with B₁(x) = x − 1/2.",
    ),
    parameterized(
        "lerch_transcendent",
        LERCH,
        "The Lerch transcendent with the required exponent and shift.",
    ),
    parameterized("jacobi_sn", JACOBI_ELLIPTIC, "The Jacobi elliptic sine."),
    parameterized("jacobi_cn", JACOBI_ELLIPTIC, "The Jacobi elliptic cosine."),
    parameterized(
        "jacobi_dn",
        JACOBI_ELLIPTIC,
        "The Jacobi elliptic delta amplitude.",
    ),
    parameterized(
        "jacobi_amplitude",
        JACOBI_ELLIPTIC,
        "The unwrapped real Jacobi amplitude.",
    ),
    parameterized(
        "hankel_first_kind",
        BESSEL,
        "The principal Hankel function of the first kind.",
    ),
    parameterized(
        "hankel_second_kind",
        BESSEL,
        "The principal Hankel function of the second kind.",
    ),
    parameterized(
        "spherical_bessel_first_kind",
        BESSEL,
        "The principal spherical Bessel function of the first kind.",
    ),
    parameterized(
        "spherical_bessel_second_kind",
        BESSEL,
        "The principal spherical Bessel function of the second kind.",
    ),
    parameterized("airy_ai", AIRY, "The entire Airy function Ai."),
    parameterized("airy_bi", AIRY, "The entire Airy function Bi."),
    parameterized(
        "bessel_first_kind",
        BESSEL,
        "The principal Bessel function J of the required order.",
    ),
    parameterized(
        "bessel_second_kind",
        BESSEL,
        "The principal Bessel function Y of the required order.",
    ),
    parameterized(
        "modified_bessel_first_kind",
        BESSEL,
        "The principal modified Bessel function I of the required order.",
    ),
    parameterized(
        "modified_bessel_second_kind",
        BESSEL,
        "The principal modified Bessel function K of the required order.",
    ),
    parameterized(
        "beta_function",
        BETA,
        "The meromorphic complete beta function.",
    ),
    parameterized(
        "beta_incomplete",
        INCOMPLETE_BETA,
        "The incomplete beta function on its principal branch.",
    ),
    parameterized(
        "beta_incomplete_regularized",
        INCOMPLETE_BETA,
        "The principal incomplete beta function divided by the complete beta function.",
    ),
    unary(
        "error_function",
        "The entire primitive of 2 exp(-z²)/√π with value zero at zero.",
    ),
    unary(
        "complementary_error_function",
        "One minus the error function, with no branch cut.",
    ),
    unary(
        "imaginary_error_function",
        "The entire primitive of 2 exp(z²)/√π with value zero at zero.",
    ),
    unary(
        "exponential_integral",
        "The exponential integral Ei, with a real principal value on the negative axis.",
    ),
    parameterized(
        "generalized_exponential_integral",
        EXPONENTIAL,
        "The generalized exponential integral of the required order on its principal branch.",
    ),
    unary(
        "logarithmic_integral",
        "The logarithmic integral li, with a real principal value for positive real arguments other than one.",
    ),
    unary(
        "sine_integral",
        "The entire sine integral, normalized to zero at zero.",
    ),
    unary(
        "cosine_integral",
        "The cosine integral with the principal logarithm.",
    ),
    unary(
        "hyperbolic_sine_integral",
        "The entire hyperbolic sine integral, normalized to zero at zero.",
    ),
    unary(
        "hyperbolic_cosine_integral",
        "The hyperbolic cosine integral with the principal logarithm.",
    ),
    unary(
        "fresnel_sine",
        "The Fresnel integral of sine with phase πz²/2.",
    ),
    unary(
        "fresnel_cosine",
        "The Fresnel integral of cosine with phase πz²/2.",
    ),
    unary(
        "gamma_function",
        "The meromorphic complete gamma function, with poles at nonpositive integers.",
    ),
    unary(
        "log_gamma",
        "The analytic logarithm of gamma on the nonpositive-real slit, normalized at one.",
    ),
    parameterized(
        "gamma_lower",
        INCOMPLETE_GAMMA,
        "The lower incomplete gamma function on its principal branch.",
    ),
    parameterized(
        "gamma_upper",
        INCOMPLETE_GAMMA,
        "The upper incomplete gamma function on its principal branch.",
    ),
    parameterized(
        "elliptic_integral_first_kind",
        ELLIPTIC,
        "The complete or incomplete elliptic integral of the first kind.",
    ),
    parameterized(
        "elliptic_integral_third_kind",
        ELLIPTIC_THIRD,
        "The complete or incomplete Legendre elliptic integral of the third kind.",
    ),
    parameterized(
        "elliptic_integral_second_kind",
        ELLIPTIC,
        "The complete or incomplete elliptic integral of the second kind.",
    ),
    parameterized(
        "polygamma",
        POLYGAMMA,
        "The order-n derivative of digamma, defined off the nonpositive integers.",
    ),
    parameterized(
        "hypergeometric",
        PFQ,
        "The generalized hypergeometric function with the supplied upper and lower lists.",
    ),
    parameterized(
        "appell_f1",
        APPELL,
        "The first Appell hypergeometric function of two variables.",
    ),
    parameterized(
        "polylog",
        POLYLOG,
        "The polylogarithm of the required order, on the principal branch.",
    ),
    parameterized(
        "zeta_function",
        ZETA,
        "Riemann zeta, or Hurwitz zeta with the supplied shift, continued away from the pole at one.",
    ),
];
