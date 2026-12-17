use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
    name: "equal_to",
    area: Area::Conditions,
    style: CallStyle::Method,
    parameters: &[
        Parameter::required("expression", Type::Expression, "The left side."),
        Parameter::required("other", Type::Expression, "The right side."),
    ],
    result: Type::Condition,
    lazy: LazyForm::No,
    claim: Claim::None {
        reason: "Builds the condition without deciding it; deciding is `always` and `sometimes`, which carry their own claims.",
    },
    certificate: Certification::None {
        reason: "There is no claim to certify; rewrites applied while building it cite their own rule theorems.",
    },
    documentation: "Returns the condition that this expression equals `other`.",
}];
