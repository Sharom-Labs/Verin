use crate::*;

const DIGITS: Parameter = Parameter::keyword(
    "digits",
    Type::Optional(&Type::Integer),
    DefaultValue::Nothing,
    "Significant decimal digits; give digits or bits, not both.",
);
const BITS: Parameter = Parameter::keyword(
    "bits",
    Type::Optional(&Type::Integer),
    DefaultValue::Nothing,
    "Significant binary bits; defaults to the precision in settings.",
);
const GUARANTEE: Certification = Certification::None {
    reason: "A numerical guarantee is not a formal proof certificate.",
};

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "exact",
        area: Area::Numeric,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "text",
            Type::Text,
            "A decimal literal, not an expression.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "The literal specifies the exact value.",
        },
        certificate: Certification::None {
            reason: "Reading a literal does not make a claim about another expression.",
        },
        documentation: "Reads a decimal literal exactly, without going through a floating-point value.",
    },
    Operation {
        name: "float",
        area: Area::Numeric,
        style: CallStyle::Constructor { on: Type::Float },
        parameters: &[
            Parameter::required("value", Type::Expression, "A closed real value."),
            DIGITS,
            BITS,
        ],
        result: Type::Float,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "correctly_rounded",
            statement: "The result is `value` rounded once to the requested precision under the current rounding mode.",
        },
        certificate: GUARANTEE,
        documentation: "Rounds a closed real value once, at the requested precision and in the current rounding mode.",
    },
    Operation {
        name: "numeric",
        area: Area::Numeric,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A closed real expression."),
            DIGITS,
            BITS,
        ],
        result: Type::Approximation,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "guaranteed_enclosure",
            statement: "The result's enclosure contains `expression` and suffices for the requested precision.",
        },
        certificate: GUARANTEE,
        documentation: "Computes an approximation with guaranteed digits, independent of the rounding setting.",
    },
    Operation {
        name: "enclosure",
        area: Area::Numeric,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "approximation",
            Type::Approximation,
            "A guaranteed approximation.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Reads the enclosure already carried by the approximation.",
        },
        certificate: GUARANTEE,
        documentation: "The closed interval of exact endpoints containing the value.",
    },
];
