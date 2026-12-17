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
            Parameter::required(
                "unknowns",
                Type::List(&Type::Expression),
                "The symbols to solve for, in the order of each solution's values; other symbols are parameters. Empty when the equations have exactly one symbol.",
            ),
            Parameter::keyword(
                "method",
                Type::Choice(&["auto", "gauss", "groebner", "polynomial", "inverse"]),
                DefaultValue::Choice("auto"),
                "How to solve: `\"auto\"` picks a method; `\"gauss\"` eliminates a linear system (Gauss–Jordan); `\"groebner\"` solves a polynomial system through a lexicographic Gröbner basis; `\"polynomial\"` finds the roots of one polynomial in one unknown; `\"inverse\"` inverts one function of the unknown (`exp`, `log`, `sin`, `cos`, `tan`) with every branch. A method that does not apply leaves the equations unsolved.",
            ),
        ],
        result: Type::Expression,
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
];
