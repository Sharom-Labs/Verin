use crate::*;

const BUILDS_ONLY: &str = "Builds the condition without deciding it; deciding is `always` and `sometimes`, which carry their own claims.";

const NOTHING_TO_CERTIFY: &str = "There is no claim to certify; rewrites applied while building it cite their own rule theorems.";

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "distribute_piecewise",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The expression to distribute over its piecewise values.",
            ),
            Parameter::keyword(
                "maximum_branches",
                Type::Optional(&Type::Integer),
                DefaultValue::Nothing,
                "A nonnegative cap on emitted branches, including the fallback. At the cap an unfinished distribution keeps the original expression with reason branch limit.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: "The result has the same value and definedness as the input.",
        },
        certificate: Certification::None {
            reason: "Distribution follows ordered branch selection; no certificate for this transformation is currently emitted.",
        },
        documentation: "Lift piecewise values in strict arguments into a single ordered piecewise result.",
    },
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
        name: "always",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "condition",
            Type::Condition,
            "The condition to decide.",
        )],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "always",
            statement: "Whether the condition holds everywhere it is defined. False requires a counterexample. Unknown asserts nothing.",
        },
        certificate: Certification::None {
            reason: "Decisions use sufficient facts or an exact witness; there is no independent predicate checker yet.",
        },
        documentation: "Whether the condition holds everywhere it is defined. False requires a counterexample. Returns Unknown when undecided.",
    },
    Operation {
        name: "sometimes",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "condition",
            Type::Condition,
            "The condition to decide.",
        )],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "sometimes",
            statement: "Whether the condition holds at some point of its defined domain. True requires a witness. Unknown asserts nothing.",
        },
        certificate: Certification::None {
            reason: "Decisions use sufficient facts or an exact witness; there is no independent predicate checker yet.",
        },
        documentation: "Whether the condition holds at some point of its defined domain. True requires a witness. Returns Unknown when undecided.",
    },
    Operation {
        name: "allows",
        area: Area::Conditions,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The value whose domain to restrict.",
            ),
            Parameter::required("condition", Type::Condition, "The condition to decide."),
        ],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "allows",
            statement: "Whether the condition can hold where this expression is defined, including its guards. Unknown asserts nothing.",
        },
        certificate: Certification::None {
            reason: "Decisions use sufficient facts or an exact witness; there is no independent predicate checker yet.",
        },
        documentation: "Whether the condition can hold where this expression is defined, including its guards. Returns Unknown when undecided.",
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
            Parameter::keyword(
                "refine",
                Type::Bool,
                DefaultValue::Bool(false),
                "Also apply targeted rewrites enabled by the new facts.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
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
