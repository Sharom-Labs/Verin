//! The operator API: formula construction, application and linearity.

use crate::{
    Area, CallStyle, Certification, Claim, DefaultValue, LazyForm, Operation, Parameter, Type,
};

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "operator.from_formula",
        area: Area::Sets,
        style: CallStyle::Static { on: Type::Operator },
        parameters: &[
            Parameter::required(
                "f",
                Type::Expression,
                "A unary formula from functions to functions.",
            ),
            Parameter::option(
                "name",
                Type::Optional(&Type::Text),
                DefaultValue::Nothing,
                "The optional name of the operator.",
            ),
        ],
        result: Type::Operator,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Wraps the defining formula without asserting an identity.",
        },
        certificate: Certification::None {
            reason: "Formula construction requires no certificate.",
        },
        documentation: "Constructs a named or anonymous operator from a formula.",
    },
    Operation {
        name: "operator.apply",
        area: Area::Sets,
        style: CallStyle::Callable,
        parameters: &[
            Parameter::required("operator", Type::Operator, "The operator to apply."),
            Parameter::required("f", Type::Expression, "The input function."),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Evaluates a defining formula by substitution.",
        },
        certificate: Certification::None {
            reason: "No independent operator replay checker is registered.",
        },
        documentation: "Applies the operator to a function.",
    },
    Operation {
        name: "operator.is_linear",
        area: Area::Sets,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "operator",
            Type::Operator,
            "The operator to check.",
        )],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "operator_linearity",
            statement: "Whether `operator` is linear on its function domain.",
        },
        certificate: Certification::None {
            reason: "No independent linearity checker is registered.",
        },
        documentation: "Reports whether the formula decides linearity, or unknown if it does not.",
    },
];
