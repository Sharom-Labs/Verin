use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "to_text",
        area: Area::Printing,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The expression to print."),
            Parameter::option(
                "form",
                Type::Optional(&Type::Choice(&["pretty", "latex", "code", "pretty_ascii"])),
                DefaultValue::Nothing,
                "The one-line form when absent; `pretty` and `pretty_ascii` select the Unicode and ASCII 2-D layouts.",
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
    },
    Operation {
        name: "to_python",
        area: Area::Printing,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to export.",
        )],
        result: Type::Text,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "An executable representation of a value is not a mathematical claim.",
        },
        certificate: Certification::None {
            reason: "Round-tripping the value is tested by executing the source in Python.",
        },
        documentation: "Returns a self-contained Python script assigning the exact value to `result`, including the definitions of its symbols.",
    },
];
