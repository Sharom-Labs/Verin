use crate::*;

const N: Parameter = Parameter::required("n", Type::Expression, "An exact integer.");
const INTEGER_LIST: Type = Type::List(&Type::Integer);
const CERTIFICATE: Certification = Certification::None {
    reason: "The algorithm establishes the result; this operation does not export a certificate.",
};

const fn operation(
    name: &'static str,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        area: Area::NumberTheory,
        style: CallStyle::Function,
        parameters,
        result,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "integer_arithmetic",
            statement: documentation,
        },
        certificate: CERTIFICATE,
        documentation,
    }
}

pub const OPERATIONS: &[Operation] = &[
    operation(
        "is_prime",
        &[N],
        Type::Truth,
        "Decides primality when it can prove the answer; a probable prime alone gives Unknown.",
    ),
    operation(
        "next_prime",
        &[N],
        Type::Integer,
        "Returns the least proven prime strictly greater than n; stops if it cannot decide an earlier candidate.",
    ),
    operation(
        "prime_factors",
        &[N],
        Type::List(&INTEGER_LIST),
        "Returns prime factors and their exponents for a positive integer below 2^64.",
    ),
    operation(
        "euler_totient",
        &[N],
        Type::Integer,
        "Counts residues coprime to a positive integer below 2^64.",
    ),
    operation(
        "divisor_sum",
        &[N],
        Type::Integer,
        "Sums all positive divisors of a positive integer below 2^64.",
    ),
    operation(
        "chinese_remainder",
        &[
            Parameter::required("residues", INTEGER_LIST, "The exact integer residues."),
            Parameter::required_keyword(
                "moduli",
                INTEGER_LIST,
                "The positive integer moduli, one per residue.",
            ),
        ],
        Type::Integer,
        "Returns the least nonnegative simultaneous residue, or raises Undefined if the congruences are inconsistent.",
    ),
];
