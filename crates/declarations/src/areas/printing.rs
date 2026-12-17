use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
    name: "to_text",
    area: Area::Printing,
    style: CallStyle::Method,
    parameters: &[
        Parameter::required("expression", Type::Expression, "The expression to print."),
        Parameter::option(
            "form",
            Type::Optional(&Type::Choice(&["pretty", "latex", "code"])),
            DefaultValue::Nothing,
            "The one-line form when absent, or a 2-D layout, LaTeX source, or code.",
        ),
    ],
    result: Type::Text,
    lazy: LazyForm::No,
    cacheable: false,
    claim: Claim::None {
        reason: "Printing returns text, which states nothing mathematical.",
    },
    certificate: Certification::None {
        reason: "There is no claim to certify; that the one-line form parses back to the same expression is a tested property.",
    },
    documentation: "Returns the expression as text in the chosen form (the engine side of str, print, and to_latex).",
}];
