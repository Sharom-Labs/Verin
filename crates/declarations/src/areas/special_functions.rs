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

pub const OPERATIONS: &[Operation] = &[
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
];
