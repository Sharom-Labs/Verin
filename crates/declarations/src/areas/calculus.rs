use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "derivative",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The expression to differentiate; an explicit matrix is differentiated entry by entry.",
            ),
            Parameter::required(
                "variable",
                Type::Expression,
                "The symbol to differentiate with respect to; other symbols are constants.",
            ),
            Parameter::option(
                "order",
                Type::Integer,
                DefaultValue::Integer(1),
                "How many times to differentiate, at least 0.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "derivative",
            statement: "Wherever `expression` is differentiable `order` times in `variable` (complex-differentiable; for a real `variable`, along the reals), the result equals that derivative; it keeps the guards of `expression`, adds a guard for every requirement of a dropped term, and is otherwise not claimed at points where the derivative does not exist (on a branch cut of `log` or a power, or where a root is zero). A piecewise value is differentiated branch by branch, each branch keeping its own requirements; nothing is claimed on the boundary of a condition that mentions `variable`, where the chosen branch's derivative may differ from the value's.",
        },
        certificate: Certification::Kind {
            kind: "derivative",
            checker: "taylor_at_points",
        },
        documentation: "Returns the derivative of this expression with respect to `variable`, `order` times.",
    },
    Operation {
        name: "jacobian",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "matrix",
                Type::Expression,
                "A column or row vector: an explicit matrix with one column or one row.",
            ),
            Parameter::required(
                "variables",
                Type::List(&Type::Expression),
                "The symbols to differentiate with respect to, one column each.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "jacobian",
            statement: "The result is the matrix whose entry in row `i` and column `j` is the derivative of entry `i` of `matrix` with respect to `variables[j]`, each as `derivative` claims; guards of all entries are on the matrix.",
        },
        certificate: Certification::Kind {
            kind: "jacobian",
            checker: "taylor_at_points",
        },
        documentation: "Returns the Jacobian matrix of this vector of expressions with respect to `variables`.",
    },
];
