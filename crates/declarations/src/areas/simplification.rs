use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
    name: "simplify",
    area: Area::Simplification,
    style: CallStyle::Method,
    parameters: &[Parameter::required(
        "expression",
        Type::Expression,
        "The expression to simplify.",
    )],
    result: Type::Expression,
    lazy: LazyForm::Yes,
    cacheable: true,
    claim: Claim::Kind {
        kind: "equivalence",
        statement: "The result equals `expression` wherever `expression` is defined, and keeps its conditions.",
    },
    certificate: Certification::Kind {
        kind: "rewrite_chain",
        checker: "rewrite_chain",
    },
    documentation: "Returns a simpler expression equal to this one.",
}];
