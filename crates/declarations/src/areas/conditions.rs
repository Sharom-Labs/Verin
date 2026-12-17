use crate::*;

const BUILDS_ONLY: &str = "Builds the condition without deciding it; deciding is `always` and `sometimes`, which carry their own claims.";

const NOTHING_TO_CERTIFY: &str = "There is no claim to certify; rewrites applied while building it cite their own rule theorems.";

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
        cacheable: false,
        claim: Claim::None {
            reason: "Builds the condition without deciding it; deciding is `always` and `sometimes`, which carry their own claims.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; rewrites applied while building it cite their own rule theorems.",
        },
        documentation: "Returns the condition that this expression equals `other`.",
    },
    Operation {
        name: "not_equal_to",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The left side."),
            Parameter::required("other", Type::Expression, "The right side."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression does not equal `other`.",
    },
    Operation {
        name: "less_than",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The left side."),
            Parameter::required("other", Type::Expression, "The right side."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression is less than `other`.",
    },
    Operation {
        name: "less_than_or_equal_to",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The left side."),
            Parameter::required("other", Type::Expression, "The right side."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression is less than or equal to `other`.",
    },
    Operation {
        name: "greater_than",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The left side."),
            Parameter::required("other", Type::Expression, "The right side."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression is greater than `other`.",
    },
    Operation {
        name: "greater_than_or_equal_to",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The left side."),
            Parameter::required("other", Type::Expression, "The right side."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression is greater than or equal to `other`.",
    },
    Operation {
        name: "element_of",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The member."),
            Parameter::required(
                "set",
                Type::Expression,
                "The set, such as `Reals` or an `Interval`.",
            ),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this expression is an element of `set`.",
    },
    Operation {
        name: "implies",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("condition", Type::Condition, "The premise."),
            Parameter::required("other", Type::Condition, "The conclusion."),
        ],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: BUILDS_ONLY,
        },
        certificate: Certification::None {
            reason: NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the condition that this condition implies `other`.",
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
        cacheable: false,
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
