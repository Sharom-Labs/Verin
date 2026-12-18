use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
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
}];
