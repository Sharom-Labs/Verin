use crate::*;

const BUILDS_ONLY: &str = "Builds the call; construction applies the function's rules, which cite their own rule theorems.";

const NOTHING_TO_CERTIFY: &str = "There is no claim beyond construction to certify; rewrites applied while building it cite their own rule theorems, checked by the function's enclosure.";

const SCALAR: &[Parameter] = &[Parameter::required(
    "expression",
    Type::Expression,
    "A scalar expression, Python int, or fractions.Fraction; use Float(value, read_as=...) for a host float.",
)];

const fn notation(
    name: &'static str,
    parameters: &'static [Parameter],
    style: CallStyle,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        area: Area::ElementaryFunctions,
        style,
        parameters,
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation,
    }
}

const fn scalar(name: &'static str, documentation: &'static str) -> Operation {
    notation(name, SCALAR, CallStyle::MathFunction, documentation)
}

const fn constant(
    name: &'static str,
    python: &'static str,
    documentation: &'static str,
) -> Operation {
    Operation {
        result: Type::NamedConstant,
        ..notation(name, &[], CallStyle::Constant { python }, documentation)
    }
}

const POINT: &[Parameter] = &[
    Parameter::required("x", Type::Expression, "The horizontal coordinate (real)."),
    Parameter::required("y", Type::Expression, "The vertical coordinate (real)."),
];

pub const OPERATIONS: &[Operation] = &[
    notation(
        "lambert_w",
        &[
            Parameter::required(
                "z",
                Type::Expression,
                "The argument of the inverse of `w*exp(w)`.",
            ),
            Parameter::required(
                "branch",
                Type::Expression,
                "An integer or a symbol declared in Integers (Python default: 0).",
            )
            .with_python_default(DefaultValue::Integer(0)),
        ],
        CallStyle::MathFunction,
        "Returns the selected branch of the Lambert W function.",
    ),
    scalar(
        "log",
        "Returns the principal natural logarithm (undefined at zero).",
    ),
    scalar("sin", "Returns the sine of the expression in radians."),
    scalar("cos", "Returns the cosine of the expression in radians."),
    scalar(
        "tan",
        "Returns the tangent of the expression in radians, where defined.",
    ),
    scalar(
        "sqrt",
        "Returns the principal square root, as a power with exponent 1/2.",
    ),
    scalar("arcsin", "Returns the principal inverse sine."),
    scalar("arccos", "Returns the principal inverse cosine."),
    scalar(
        "arctan",
        "Returns the principal inverse tangent, where defined.",
    ),
    notation(
        "arctan_xy",
        POINT,
        CallStyle::MathFunction,
        "Returns the angle of (x, y) in (-π, π], excluding the origin.",
    ),
    scalar("sinh", "Returns the hyperbolic sine."),
    scalar("cosh", "Returns the hyperbolic cosine."),
    scalar("tanh", "Returns the hyperbolic tangent, where defined."),
    scalar("arsinh", "Returns the principal inverse hyperbolic sine."),
    scalar("arcosh", "Returns the principal inverse hyperbolic cosine."),
    scalar(
        "artanh",
        "Returns the principal inverse hyperbolic tangent, where defined.",
    ),
    scalar("sec", "Constructs the reciprocal of cosine."),
    scalar("csc", "Constructs the reciprocal of sine."),
    scalar("cot", "Constructs cosine divided by sine."),
    scalar("sech", "Constructs the reciprocal of hyperbolic cosine."),
    scalar("csch", "Constructs the reciprocal of hyperbolic sine."),
    scalar(
        "coth",
        "Constructs hyperbolic cosine divided by hyperbolic sine.",
    ),
    constant("pi", "pi", "The exact circle constant π."),
    constant("e", "E", "The exact base of the natural logarithm, exp(1)."),
    constant(
        "i",
        "I",
        "The exact imaginary unit, the principal square root of -1.",
    ),
    Operation {
        name: "magnitude",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression whose magnitude to take.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the magnitude |z| of this expression (Python's `abs(z)` calls it).",
    },
    Operation {
        name: "conjugate",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to conjugate.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the complex conjugate of this expression.",
    },
    Operation {
        name: "real_part",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression whose real part to take.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the real part of this expression.",
    },
    Operation {
        name: "imaginary_part",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression whose imaginary part to take.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the imaginary part of this expression, a real value.",
    },
    Operation {
        name: "sign",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression whose sign to take.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the sign z/|z| of this expression, and 0 at zero.",
    },
    Operation {
        name: "phase",
        area: Area::ElementaryFunctions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression whose phase to take; it must be nonzero.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the phase (principal argument, in (-π, π]) of this expression, undefined at zero.",
    },
];
