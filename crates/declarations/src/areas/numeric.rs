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
            "value",
            Type::DecimalLiteral,
            "Decimal text or a Python float read as printed, not an expression.",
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
        documentation: "Reads decimal text exactly, including exponents. A Python float is read as printed.",
    },
    Operation {
        name: "float",
        area: Area::Numeric,
        style: CallStyle::Constructor { on: Type::Float },
        parameters: &[
            Parameter::required(
                "value",
                Type::FloatInput,
                "A closed real value, decimal text, or a host float.",
            ),
            DIGITS,
            BITS,
            Parameter::keyword(
                "read_as",
                Type::Optional(&Type::Choice(&["printed", "stored"])),
                DefaultValue::Nothing,
                "Required for text or a host float. Choose its decimal reading or its stored binary value.",
            ),
        ],
        result: Type::Float,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Rounding computes a new numerical value rather than proving an exact equality.",
        },
        certificate: GUARANTEE,
        documentation: "Rounds a closed real value once, at the requested precision and in the current rounding mode.",
    },
    Operation {
        name: "float_bits",
        area: Area::Numeric,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "value",
            Type::Float,
            "A rounded Float.",
        )],
        result: Type::Integer,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Reads the precision stored with the Float.",
        },
        certificate: GUARANTEE,
        documentation: "The stored binary precision, in bits.",
    },
    Operation {
        name: "numeric",
        area: Area::Numeric,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "A closed real or complex expression.",
            ),
            DIGITS,
            BITS,
        ],
        result: Type::Approximation,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "The enclosure carries a numerical guarantee, not a formal claim.",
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
        result: Type::Enclosure,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Reads the enclosure already carried by the approximation.",
        },
        certificate: GUARANTEE,
        documentation: "A closed real interval or a complex rectangle with exact endpoints.",
    },
    Operation {
        name: "complex_interval",
        area: Area::Numeric,
        style: CallStyle::Constructor {
            on: Type::ComplexInterval,
        },
        parameters: &[
            Parameter::required_keyword("real", Type::Expression, "The real component Interval."),
            Parameter::required_keyword(
                "imaginary",
                Type::Expression,
                "The imaginary component Interval.",
            ),
        ],
        result: Type::ComplexInterval,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Constructs a rectangle without claiming it encloses a particular number.",
        },
        certificate: GUARANTEE,
        documentation: "Constructs the rectangle given by two real intervals.",
    },
    component("complex_interval_real", "The real component Interval."),
    component(
        "complex_interval_imaginary",
        "The imaginary component Interval.",
    ),
];

const RECTANGLE: &[Parameter] = &[Parameter::required(
    "rectangle",
    Type::ComplexInterval,
    "A complex rectangle.",
)];

const fn component(name: &'static str, documentation: &'static str) -> Operation {
    Operation {
        name,
        area: Area::Numeric,
        style: CallStyle::Property,
        parameters: RECTANGLE,
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Reads one component of the rectangle.",
        },
        certificate: GUARANTEE,
        documentation,
    }
}
