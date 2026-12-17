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
                "The symbol to differentiate with respect to, or a call of an undefined function such as `q(t)` (or of its derivative), taken as an independent variable; other symbols are constants.",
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
            statement: "Wherever `expression` is differentiable `order` times in `variable` (complex-differentiable; for a real `variable`, along the reals; a call variable such as `q(t)` is replaced by a fresh symbol, differentiated with respect to, and put back), the result equals that derivative, with undefined functions differentiated by the chain rule through `derivative_of(f, i)` heads (mixed partials taken to commute); it keeps the guards of `expression`, adds a guard for every requirement of a dropped term, and adds a guard for every rule that holds only off a branch cut (`¬(w ∈ NonpositiveReals)` for `log`, non-integer and varying powers, `phase`, and the inverse functions; `x > 0 ∨ y ≠ 0` for `arctan2(y, x)`), omitted where the facts prove it or the path stays on the real line (a real argument along a real variable); where a guard fails nothing is claimed, and where the derivative does not exist (a zero of a root's argument) nothing is claimed either. A piecewise value is differentiated branch by branch, each branch keeping its own requirements and cut guards; nothing is claimed on the boundary of a condition that mentions `variable`, where the chosen branch's derivative may differ from the value's.",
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
                "The symbols (or calls of undefined functions such as `q(t)`, taken as independent variables) to differentiate with respect to, one column each.",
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
