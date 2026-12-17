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
            statement: "The result divides `expression` and `other` as polynomials over the rationals (the Gaussian rationals when either contains `I`), and every common divisor divides it; normalized to a positive leading coefficient (positive real part and nonnegative imaginary part) with the gcd of the contents.",
        },
        certificate: Certification::Kind {
            kind: "gcd_cofactors",
            checker: "gcd_cofactors",
        },
        documentation: "Returns the greatest common divisor of two polynomials over the rationals, or over the Gaussian rationals when either contains `I`.",
    },
    Operation {
        name: "pseudo_remainder",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The dividend, a polynomial.",
            ),
            Parameter::required(
                "other",
                Type::Expression,
                "The divisor, a nonzero polynomial.",
            ),
            VARIABLE,
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "pseudo_remainder",
            statement: "For degrees `m >= n` in `variable`, `lc(other)**(m - n + 1) * expression = q * other + result` for a polynomial `q`, with the result of degree below `n`; for `m < n` the result is `expression`.",
        },
        certificate: Certification::None {
            reason: "The polynomial-identity checker does not take an existential quotient yet; the core's identity is property-tested.",
        },
        documentation: "Returns the pseudo-remainder of two polynomials in `variable`, the other symbols being coefficients.",
    },
    Operation {
        name: "subresultants",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A polynomial."),
            Parameter::required("other", Type::Expression, "Another polynomial."),
            VARIABLE,
        ],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "subresultant_sequence",
            statement: "The result is `[f, g, ...]` with `f` the argument of larger degree in `variable` (`expression` on a tie), followed by the determinantal subresultants `S_(d - 1)(f, g)`, `d` the degree of the element before, up to the last nonzero one.",
        },
        certificate: Certification::None {
            reason: "A Sylvester-determinant checker at sample points is planned; the core is property-tested against Sylvester determinants.",
        },
        documentation: "Returns the subresultant polynomial remainder sequence of two polynomials in `variable`.",
    },
    Operation {
        name: "resultant",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A polynomial."),
            Parameter::required("other", Type::Expression, "Another polynomial."),
            VARIABLE,
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "resultant",
            statement: "The result is the determinant of the Sylvester matrix of `expression` and `other` in `variable`, `expression`'s rows first; zero when either is zero.",
        },
        certificate: Certification::None {
            reason: "A Sylvester-determinant checker at sample points is planned; the core is property-tested against Sylvester determinants.",
        },
        documentation: "Returns the resultant of two polynomials in `variable`, a polynomial in the other symbols that vanishes exactly when they have a common factor.",
    },
    Operation {
        name: "discriminant",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "A polynomial of degree at least 1 in `variable`.",
            ),
            VARIABLE,
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "discriminant",
            statement: "For degree `m >= 1` in `variable`, the result is `(-1)**(m (m - 1) / 2) * resultant(expression, d expression / d variable) / lc(expression)`.",
        },
        certificate: Certification::None {
            reason: "A Sylvester-determinant checker at sample points is planned; the core is property-tested against Sylvester determinants.",
        },
        documentation: "Returns the discriminant of a polynomial in `variable`, which vanishes exactly when it has a repeated factor.",
    },
    Operation {
        name: "degree",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A nonzero polynomial."),
            Parameter::required(
                "variables",
                Type::List(&Type::Expression),
                "The variables to count; other symbols are coefficients.",
            ),
        ],
        result: Type::Integer,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "degree",
            statement: "The result is the largest total degree in `variables` of a term of `expression` expanded as a polynomial, the other symbols being coefficients.",
        },
        certificate: Certification::None {
            reason: "Reading the expanded polynomial is the whole computation; a checker would repeat it.",
        },
        documentation: "Returns the total degree of a polynomial in `variables`.",
    },
];

const VARIABLE: Parameter = Parameter::required(
    "variable",
    Type::Expression,
    "The main variable; other symbols are coefficients.",
);
