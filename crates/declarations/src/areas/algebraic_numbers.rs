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
const ROOTS_CLAIM: &str = "The result lists every root of `polynomial` in `variable` (with multiplicity), in root order: real roots ascending, then the others by real part, then by the size of the imaginary part, negative imaginary part first. Each is a rational, a canonical radical, or `root(#1 ↦ p(#1), k)` for an irreducible factor `p`.";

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
];
