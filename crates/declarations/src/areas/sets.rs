//! Set construction and algebra, and the operator API.

use crate::{
    Area, CallStyle, Certification, Claim, DefaultValue, LazyForm, Operation, Parameter, Type,
};

const fn set_operation(
    name: &'static str,
    style: CallStyle,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        area: Area::Sets,
        style,
        parameters,
        result,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Constructs a set expression.",
        },
        certificate: Certification::None {
            reason: "No set algebra checker is registered.",
        },
        documentation,
    }
}

const OPERANDS: &[Parameter] = &[
    Parameter::required("set", Type::SetExpression, "The first set."),
    Parameter::required("other", Type::SetExpression, "The second set."),
];

const GEOMETRIC_DIMENSION: Parameter = Parameter::required(
    "dimension",
    Type::Expression,
    "The nonnegative integer dimension.",
);

pub const OPERATIONS: &[Operation] = &[
    set_operation(
        "euclidean_space",
        CallStyle::NamedFunction {
            python: "EuclideanSpace",
        },
        &[GEOMETRIC_DIMENSION],
        Type::SetExpression,
        "Constructs the domain of real points in the given dimension.",
    ),
    set_operation(
        "unit_vectors",
        CallStyle::NamedFunction {
            python: "UnitVectors",
        },
        &[GEOMETRIC_DIMENSION],
        Type::SetExpression,
        "Constructs the domain of real vectors with Euclidean length one.",
    ),
    set_operation(
        "interval",
        CallStyle::Constructor { on: Type::Interval },
        &[
            Parameter::required("start", Type::Expression, "The lower endpoint."),
            Parameter::required("end", Type::Expression, "The upper endpoint."),
            Parameter::option(
                "left_open",
                Type::Bool,
                DefaultValue::Bool(false),
                "Whether the lower endpoint is excluded.",
            ),
            Parameter::option(
                "right_open",
                Type::Bool,
                DefaultValue::Bool(false),
                "Whether the upper endpoint is excluded.",
            ),
        ],
        Type::Interval,
        "Constructs a real interval, closed by default.",
    ),
    set_operation(
        "finite_set",
        CallStyle::Constructor {
            on: Type::FiniteSet,
        },
        &[Parameter::variadic(
            "members",
            &Type::Expression,
            "The elements of the set.",
        )],
        Type::FiniteSet,
        "Constructs a finite set from its members.",
    ),
    set_operation(
        "image_set",
        CallStyle::Constructor { on: Type::ImageSet },
        &[
            Parameter::required(
                "element",
                Type::ExpressionOrTuple,
                "The expression or tuple produced by each admissible choice.",
            ),
            Parameter::variadic(
                "parameters",
                &Type::Expression,
                "Symbols ranging over their declared domains.",
            ),
            Parameter::keyword(
                "where",
                Type::Optional(&Type::Condition),
                DefaultValue::Nothing,
                "An additional condition the parameters must satisfy.",
            ),
        ],
        Type::ImageSet,
        "Constructs a set from the image of the parameters over their declared domains, restricted by `where`.",
    ),
    set_operation(
        "union",
        CallStyle::Method,
        OPERANDS,
        Type::SetExpression,
        "Returns elements in either set.",
    ),
    set_operation(
        "intersection",
        CallStyle::Method,
        OPERANDS,
        Type::SetExpression,
        "Returns elements in both sets.",
    ),
    set_operation(
        "difference",
        CallStyle::Method,
        OPERANDS,
        Type::SetExpression,
        "Returns elements in this set but not the other.",
    ),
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
