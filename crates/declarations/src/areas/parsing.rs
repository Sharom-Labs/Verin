use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "parse",
        area: Area::Parsing,
        style: CallStyle::Static {
            on: Type::Expression,
        },
        parameters: &[
            Parameter::required("text", Type::Text, "Math text, not Python code."),
            Parameter::keyword(
                "hold",
                Type::Bool,
                DefaultValue::Bool(false),
                "Keeps the expression exactly as written.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "The text is the specification, so reading it states nothing to prove.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; that parsing the one-line form of any expression gives it back is a tested property.",
        },
        documentation: "Reads math text into an expression, resolving names in the workspace.",
    },
    Operation {
        name: "characters",
        area: Area::Parsing,
        style: CallStyle::Function,
        parameters: &[
            Parameter::option(
                "group",
                Type::Optional(&Type::Text),
                DefaultValue::Nothing,
                "An exact character group, or None for every group.",
            ),
            Parameter::keyword(
                "search",
                Type::Optional(&Type::Text),
                DefaultValue::Nothing,
                "Case-insensitive text in the name, LaTeX, or meaning.",
            ),
        ],
        result: Type::List(&Type::List(&Type::Text)),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Lists the character table rather than computing a mathematical result.",
        },
        certificate: Certification::None {
            reason: "There is no mathematical claim to certify.",
        },
        documentation: "Lists the special characters accepted by the parser, optionally filtered by group and search text.",
    },
];
