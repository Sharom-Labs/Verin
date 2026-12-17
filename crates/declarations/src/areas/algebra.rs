use crate::*;

const EQUAL_WHERE_DEFINED: &str = "The result equals `expression` wherever `expression` is defined, and is undefined (by its guards) wherever `expression` is.";

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "expand",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to expand.",
        )],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: EQUAL_WHERE_DEFINED,
        },
        certificate: Certification::Kind {
            kind: "expansion",
            checker: "polynomial_identity",
        },
        documentation: "Returns this expression with products and nonnegative integer powers of sums multiplied out.",
    },
    Operation {
        name: "factor",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The polynomial or rational function to factor.",
        )],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "factorization",
            statement: "The result is a rational constant times powers of primitive integer polynomials, equal to `expression` wherever `expression` is defined; factors in one generator are irreducible over the rationals, others are square-free.",
        },
        certificate: Certification::Kind {
            kind: "factorization",
            checker: "polynomial_identity",
        },
        documentation: "Returns this expression as a product of powers of polynomials over the rationals.",
    },
    Operation {
        name: "cancel",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The rational function to reduce.",
        )],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: "The result is `c * p / q` with `p` and `q` coprime expanded polynomials, equal to `expression` wherever `expression` is defined, and guarded so it is undefined wherever `expression` is.",
        },
        certificate: Certification::Kind {
            kind: "gcd_cofactors",
            checker: "polynomial_identity",
        },
        documentation: "Returns this rational function in lowest terms, keeping a guard for every zero of a cancelled factor.",
    },
    Operation {
        name: "together",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to put over a common denominator.",
        )],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: EQUAL_WHERE_DEFINED,
        },
        certificate: Certification::Kind {
            kind: "expansion",
            checker: "polynomial_identity",
        },
        documentation: "Returns this expression as one fraction over the least common denominator of its terms.",
    },
    Operation {
        name: "gcd",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A polynomial."),
            Parameter::required("other", Type::Expression, "Another polynomial."),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "greatest_common_divisor",
            statement: "The result divides `expression` and `other` as polynomials over the rationals, and every common divisor divides it; normalized to a positive leading coefficient with the gcd of the rational contents.",
        },
        certificate: Certification::Kind {
            kind: "gcd_cofactors",
            checker: "gcd_cofactors",
        },
        documentation: "Returns the greatest common divisor of two polynomials over the rationals.",
    },
];
