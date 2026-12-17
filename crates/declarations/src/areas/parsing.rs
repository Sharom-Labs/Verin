use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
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
}];
