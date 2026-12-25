use crate::*;

const EQUAL_WHERE_DEFINED: &str = "The result equals `expression` wherever `expression` is defined, and is undefined (by its guards) wherever `expression` is.";

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "polynomial_ring",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required("names", Type::RingNames, "The ordered indeterminate names."),
            Parameter::required(
                "coefficient_domain",
                Type::Expression,
                "The coefficient domain.",
            ),
        ],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Ring construction and evaluation define their values.",
        },
        certificate: Certification::None {
            reason: "No ring checker is registered.",
        },
        documentation: "Returns a polynomial ring followed by its scoped indeterminates in order.",
    },
    Operation {
        name: "finite_field",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "q",
            Type::Integer,
            "The order of the field, a prime power.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Ring construction and evaluation define their values.",
        },
        certificate: Certification::None {
            reason: "No ring checker is registered.",
        },
        documentation: "Returns the finite field of prime power order q.",
    },
    Operation {
        name: "ring",
        area: Area::Algebra,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Ring construction and evaluation define their values.",
        },
        certificate: Certification::None {
            reason: "No ring checker is registered.",
        },
        documentation: "Returns the polynomial ring of this indeterminate or ring expression.",
    },
    Operation {
        name: "polynomial_ring.apply",
        area: Area::Algebra,
        style: CallStyle::Callable,
        parameters: &[
            Parameter::required("ring", Type::Expression, "The ring."),
            Parameter::required("expression", Type::Expression, "The expression."),
            Parameter::keyword(
                "variables",
                Type::Optional(&Type::Mapping(&Type::Expression, &Type::Expression)),
                DefaultValue::Nothing,
                "Map symbols to distinct generators. Unmapped names match exactly.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Ring construction and evaluation define their values.",
        },
        certificate: Certification::None {
            reason: "No ring checker is registered.",
        },
        documentation: "Converts an expression into this ring, completing the variable map by exact name.",
    },
    Operation {
        name: "polynomial_ring.evaluate",
        area: Area::Algebra,
        style: CallStyle::Callable,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The expression."),
            Parameter::required(
                "values",
                Type::RingValues,
                "A mapping from indeterminates to values, or a single point for a one-variable ring.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Ring construction and evaluation define their values.",
        },
        certificate: Certification::None {
            reason: "No ring checker is registered.",
        },
        documentation: "Evaluates this ring expression at the supplied points, retaining its ring for a partial mapping.",
    },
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
        lazy: LazyForm::DeferredByDefault,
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
            kind: "cancellation",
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
        name: "apart",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "A rational function with rational coefficients.",
            ),
            Parameter::required("variable", Type::Expression, "The indeterminate."),
        ],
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
        documentation: "Returns this rational function as a polynomial plus partial fractions over the rational numbers. A guard keeps each cancelled pole excluded.",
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
            statement: "The result divides `expression` and `other` over their supported coefficient field, and every common divisor divides it. With rational or Gaussian rational coefficients it has the gcd of the contents and a canonical leading coefficient (positive real part and nonnegative imaginary part); with other supported algebraic coefficients it is monic when nonzero.",
        },
        certificate: Certification::Kind {
            kind: "gcd_cofactors",
            checker: "gcd_cofactors",
        },
        documentation: "Returns the greatest common divisor over the rationals or Gaussian rationals. With other numeric radical coefficients the result is monic: a monomial operand can be handled when the coefficient support is known, and otherwise univariate polynomials of degree at most 512 with a single rational radical of order at most 32 are supported when the requisite coefficient inverses exist. Independent symbolic radicals can be polynomial generators. Composite radicals that can interact with other generators and unsupported algebraic constants can be undecided.",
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
        certificate: Certification::Kind {
            kind: "pseudo_division",
            checker: "pseudo_division",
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
        certificate: Certification::Kind {
            kind: "subresultant_sequence",
            checker: "sylvester_determinants",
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
        certificate: Certification::Kind {
            kind: "resultant",
            checker: "sylvester_determinants",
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
        certificate: Certification::Kind {
            kind: "discriminant",
            checker: "sylvester_determinants",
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
        certificate: Certification::Kind {
            kind: "degree",
            checker: "degree_count",
        },
        documentation: "Returns the total degree of a polynomial in `variables`.",
    },
    Operation {
        name: "groebner_basis",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[POLYNOMIALS, VARIABLES, ORDER, MODULUS],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "groebner_basis",
            statement: "The result is the reduced Gröbner basis of the ideal `polynomials` generate in `variables` under `order` (over the integers modulo `modulus` when given), sorted by decreasing leading monomial; over the rationals each element is scaled to a primitive integer polynomial with a positive leading coefficient, modulo a prime it is monic.",
        },
        certificate: Certification::Kind {
            kind: "groebner_basis",
            checker: "buchberger_criterion",
        },
        documentation: "Returns the reduced Gröbner basis of the ideal generated by polynomials in the given variables.",
    },
    Operation {
        name: "reduce",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The polynomial to reduce."),
            Parameter::required(
                "polynomials",
                Type::List(&Type::Expression),
                "The divisors, nonzero polynomials, used in this order.",
            ),
            VARIABLES,
            ORDER,
            MODULUS,
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "polynomial_reduction",
            statement: "`expression - result` is a combination of `polynomials` with polynomial quotients, and no term of the result is divisible by the leading monomial of any of `polynomials` under `order`; when `polynomials` is a Gröbner basis the result is the unique normal form.",
        },
        certificate: Certification::Kind {
            kind: "polynomial_reduction",
            checker: "buchberger_criterion",
        },
        documentation: "Returns the remainder of this polynomial on division by a list of polynomials, every term reduced.",
    },
    Operation {
        name: "is_in_ideal",
        area: Area::Algebra,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The polynomial to test."),
            POLYNOMIALS,
            VARIABLES,
            MODULUS,
        ],
        result: Type::Bool,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "ideal_membership",
            statement: "The result is whether `expression` is a combination of `polynomials` with polynomial coefficients in `variables` (over the integers modulo `modulus` when given).",
        },
        certificate: Certification::Kind {
            kind: "ideal_membership",
            checker: "buchberger_criterion",
        },
        documentation: "Returns whether this polynomial lies in the ideal generated by polynomials.",
    },
    Operation {
        name: "is_zero_dimensional",
        area: Area::Algebra,
        style: CallStyle::Function,
        parameters: &[POLYNOMIALS, VARIABLES, MODULUS],
        result: Type::Bool,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "zero_dimensional",
            statement: "The result is whether the polynomials have finitely many common zeros, and at least one, over an algebraic closure of the coefficients.",
        },
        certificate: Certification::Kind {
            kind: "zero_dimensional",
            checker: "buchberger_criterion",
        },
        documentation: "Returns whether the ideal generated by polynomials has finitely many common zeros, and at least one.",
    },
];

const POLYNOMIALS: Parameter = Parameter::required(
    "polynomials",
    Type::List(&Type::Expression),
    "The generators of the ideal, polynomials in `variables`.",
);

const VARIABLES: Parameter = Parameter::required(
    "variables",
    Type::List(&Type::Expression),
    "Every symbol of the polynomials, the first the largest in lexicographic order.",
);

const ORDER: Parameter = Parameter::keyword(
    "order",
    Type::Choice(&[
        "lexicographic",
        "graded_lexicographic",
        "graded_reverse_lexicographic",
    ]),
    DefaultValue::Choice("lexicographic"),
    "The monomial order.",
);

const MODULUS: Parameter = Parameter::keyword(
    "modulus",
    Type::Optional(&Type::Integer),
    DefaultValue::Nothing,
    "Compute over the integers modulo this prime instead of the rationals.",
);

const VARIABLE: Parameter = Parameter::required(
    "variable",
    Type::Expression,
    "The main variable; other symbols are coefficients.",
);
