use crate::*;

const POLYNOMIAL: Parameter = Parameter::required(
    "polynomial",
    Type::Expression,
    "A nonconstant polynomial in `variable` with rational coefficients.",
);
const VARIABLE: Parameter = Parameter::required(
    "variable",
    Type::Expression,
    "The polynomial's variable, a symbol.",
);
const ROOTS_CLAIM: &str = "The result lists every root of `polynomial` in `variable` (with multiplicity), in root order: real roots ascending, then the others by real part, then by the size of the imaginary part, negative imaginary part first. Each is a rational, a canonical radical, or `root((t ↦ p(t)), k)` for an irreducible factor `p`.";

const ALGEBRAIC: Parameter = Parameter::required(
    "expression",
    Type::Expression,
    "An algebraic constant built from rationals, root values, sums, products and rational powers.",
);

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "root_of",
        area: Area::AlgebraicNumbers,
        style: CallStyle::Method,
        parameters: &[
            POLYNOMIAL,
            VARIABLE,
            Parameter::required(
                "index",
                Type::Integer,
                "Which root, from 0, in root order (counted with multiplicity).",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "root_isolation",
            statement: "The result is the root of `polynomial` at `index` in root order (see `all_roots`).",
        },
        certificate: Certification::Kind {
            kind: "root_isolation",
            checker: "root_counts",
        },
        documentation: "Returns the root of this polynomial at `index` (from 0): real roots ascending, then the others by real part and imaginary part; a rational, a canonical radical, or an exact root value.",
    },
    Operation {
        name: "all_roots",
        area: Area::AlgebraicNumbers,
        style: CallStyle::Method,
        parameters: &[POLYNOMIAL, VARIABLE],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "root_isolation",
            statement: ROOTS_CLAIM,
        },
        certificate: Certification::Kind {
            kind: "root_isolation",
            checker: "root_counts",
        },
        documentation: "Returns every root of this polynomial, with multiplicity, in root order.",
    },
    Operation {
        name: "real_roots",
        area: Area::AlgebraicNumbers,
        style: CallStyle::Method,
        parameters: &[POLYNOMIAL, VARIABLE],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::Kind {
            kind: "root_isolation",
            statement: "The result lists the real roots of `polynomial` in `variable`, with multiplicity, ascending.",
        },
        certificate: Certification::Kind {
            kind: "root_isolation",
            checker: "root_counts",
        },
        documentation: "Returns the real roots of this polynomial, with multiplicity, ascending.",
    },
    Operation {
        name: "minimal_polynomial",
        area: Area::AlgebraicNumbers,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "An algebraic constant, square exact rational matrix, or matrix of order at most two with rational entries and finite scalar symbols.",
            ),
            VARIABLE,
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "algebraic_value",
            statement: "For an algebraic scalar, the primitive irreducible integer polynomial with positive leading coefficient vanishing at the expression.",
        },
        certificate: Certification::Kind {
            kind: "algebraic_value",
            checker: "algebraic_value",
        },
        documentation: "Returns the minimal polynomial: primitive integer form for an algebraic scalar, or the monic polynomial of least degree annihilating a supported square matrix. For symbolic matrices of order at most two it keeps the cases on which the degree changes. The algebraic-value checker covers scalar inputs only.",
    },
    Operation {
        name: "to_root",
        area: Area::AlgebraicNumbers,
        style: CallStyle::Method,
        parameters: &[ALGEBRAIC],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "algebraic_value",
            statement: "The result represents the same algebraic number at the selected root of its minimal polynomial.",
        },
        certificate: Certification::Kind {
            kind: "algebraic_value",
            checker: "algebraic_value",
        },
        documentation: "Returns this algebraic value as a single root, folding rational, quadratic and binomial roots as for root_of (proposed name).",
    },
];
