use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "solve",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "An equation `lhs.equal_to(rhs)`, a conjunction of equations (`eq1 & eq2`), or an expression meaning `expression = 0`.",
            ),
            Parameter::variadic(
                "unknowns",
                &Type::Expression,
                "The symbols to solve for, in the order of each solution's values; other symbols are parameters. Empty when the equations have exactly one symbol.",
            ),
            Parameter::keyword(
                "method",
                Type::Choice(&[
                    "auto",
                    "gauss",
                    "groebner",
                    "polynomial",
                    "inverse",
                    "lu",
                    "resultant",
                    "separable",
                ]),
                DefaultValue::Choice("auto"),
                "How to solve: `\"auto\"` picks a method; `\"gauss\"` eliminates a linear system (Gauss–Jordan); `\"groebner\"` solves a polynomial system through a lexicographic Gröbner basis; `\"polynomial\"` finds the roots of one polynomial in one unknown; `\"inverse\"` inverts one function of the unknown (`exp`, `log`, `sin`, `cos`, `tan`) with every branch. `\"lu\"` factors a linear system, `\"resultant\"` eliminates polynomial unknowns, and `\"separable\"` is for first-order differential equations. A method that does not apply leaves the equations unsolved.",
            ),
            Parameter::keyword(
                "domain",
                Type::Optional(&Type::Mapping(&Type::Expression, &Type::Expression)),
                DefaultValue::Nothing,
                "Restrict each unknown to the intersection with its declared domain. For a single unknown Python also accepts a set.",
            ),
            Parameter::keyword(
                "given",
                Type::Optional(&Type::Mapping(&Type::Expression, &Type::Expression)),
                DefaultValue::Nothing,
                "Initial or boundary values for a function unknown.",
            ),
            Parameter::keyword(
                "over",
                Type::Optional(&Type::Mapping(&Type::Expression, &Type::Expression)),
                DefaultValue::Nothing,
                "Independent variables and their regions for a differential equation.",
            ),
            Parameter::keyword(
                "modulus",
                Type::Optional(&Type::Integer),
                DefaultValue::Nothing,
                "Seek residue classes for a congruence, not ordinary roots.",
            ),
            Parameter::keyword(
                "for_all",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "Match coefficients for an identity in this symbol, not a parameter case split.",
            ),
            Parameter::keyword(
                "method_exclude",
                Type::Optional(&Type::List(&Type::Text)),
                DefaultValue::Nothing,
                "Methods to remove after selection. Exclusion wins.",
            ),
        ],
        result: Type::Solution,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "solution_set",
            statement: "The result is `solution(equations, unknowns, cases)`. The cases' conditions on the parameters cover every value without overlap. Under each condition, every member of the case's set (a value, or a tuple in the order of `unknowns`, for every value of the symbols an `ImageSet` ranges over) satisfies the equations and lies in the unknowns' domains, and the set holds every solution there unless part of it is the unevaluated `solve(equations, unknowns)`, which stands for the solutions not found.",
        },
        certificate: Certification::Kind {
            kind: "solution_set",
            checker: "substitute_solutions",
        },
        documentation: "Returns every solution of the equations for the unknowns: a Solution whose cases cover every parameter value, the part no method solves left as the unevaluated solve(...).",
    },
    Operation {
        name: "explicit",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::Solution,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Already explicit branches are unchanged.",
        },
        certificate: Certification::None {
            reason: "No new mathematical claim.",
        },
        documentation: "Returns the explicit solution, preserving cases, guards and any unevaluated regions.",
    },
    Operation {
        name: "when",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "A Solution."),
            Parameter::required(
                "condition",
                Type::Condition,
                "A condition on the parameters, such as `a.not_equal_to(0)`.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Selection only: the kept cases are the solution's own, their conditions joined with `condition`.",
        },
        certificate: Certification::None {
            reason: "Selection only: nothing new is computed.",
        },
        documentation: "Returns the cases of this solution compatible with `condition`.",
    },
    Operation {
        name: "solution_cases",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::List(&Type::Expression)),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the cases: for each, its condition and the solution under it alone, `[[condition, solution], ...]`, covering every parameter value without overlap.",
    },
    Operation {
        name: "solution_values",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::List(&Type::Expression)),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the finite solutions in a fixed order, each the values of the unknowns in their order. Raises for an answer that is infinite, split into cases, or not found in full.",
    },
    Operation {
        name: "solution_unknowns",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the unknowns solved for, in order.",
    },
    Operation {
        name: "solution_set",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the answer set: a set (`FiniteSet`, `ImageSet`, their `Union`, with the unevaluated `solve(...)` for what was not found), or a piecewise value of sets for cases.",
    },
    Operation {
        name: "solution_is_finite",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::Truth,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns whether there are finitely many solutions in every case: unknown when part of the answer is not found.",
    },
    Operation {
        name: "solution_free_unknowns",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the unknowns left free in a family, such as `y` for `x + y = 1` solved for `x, y`.",
    },
    Operation {
        name: "solution_introduced_symbols",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the symbols the solver introduced to range over a family, such as the integer `n` of `n·π` for `sin(x) = 0`.",
    },
    Operation {
        name: "solution_general",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::List(&Type::List(&Type::Expression)),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns the one family of the answer as `[[unknown, value], ...]` for the solved unknowns (free unknowns have no value). Raises when several families are needed, the answer is split into cases, or it is not found in full.",
    },
    Operation {
        name: "solution_definedness",
        area: Area::Solving,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "A Solution.",
        )],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of a solution.",
        },
        certificate: Certification::None {
            reason: "Nothing is computed: the solution's own parts are returned.",
        },
        documentation: "Returns where the equations are defined, as a condition on the parameters (`y ≠ 0` for `(x + 1)/y = 0`); `true` when they are defined everywhere.",
    },
];
