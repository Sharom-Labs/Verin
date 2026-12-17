use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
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
    },
    Operation {
        name: "assume",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The value to restrict."),
            Parameter::required(
                "condition",
                Type::Condition,
                "The condition to attach, such as `x >= 0`.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        claim: Claim::Kind {
            kind: "restriction",
            statement: "The result equals `expression` wherever `expression` is defined and `condition` holds, and carries `condition` as a guard.",
        },
        certificate: Certification::Kind {
            kind: "rewrite_chain",
            checker: "rewrite_chain",
        },
        documentation: "Returns this value restricted to where `condition` holds, with the rewrites the condition enables applied.",
    },
];
