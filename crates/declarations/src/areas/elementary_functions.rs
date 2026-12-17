use crate::*;

const BUILDS_ONLY: &str = "Builds the call; construction applies the function's rules, which cite their own rule theorems.";

const NOTHING_TO_CERTIFY: &str = "There is no claim beyond construction to certify; rewrites applied while building it cite their own rule theorems, checked by the function's enclosure.";

pub const OPERATIONS: &[Operation] = &[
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
