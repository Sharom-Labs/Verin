use crate::*;

const NO_LIMIT_RECEIVER: &[Parameter] = &[Parameter::required(
    "answer",
    Type::NoLimit,
    "A proved nonexistence result.",
)];

const fn evidence_property(
    name: &'static str,
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        area: Area::Calculus,
        style: CallStyle::Property,
        parameters: NO_LIMIT_RECEIVER,
        result,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Reads evidence carried by the value.",
        },
        certificate: Certification::None {
            reason: "This only reads an existing value.",
        },
        documentation,
    }
}

const DISCRETE_PARAMETERS: &[Parameter] = &[
    Parameter::required("expression", Type::Expression, "The summand or factor."),
    Parameter::required(
        "variables",
        Type::ExpressionOrTuple,
        "A bound symbol or tuple of bound symbols.",
    ),
    Parameter::required(
        "over",
        Type::ExpressionOrTuple,
        "A countable set or a pair of inclusive integer endpoints.",
    ),
];

const fn discrete(name: &'static str, documentation: &'static str, lazy: LazyForm) -> Operation {
    Operation {
        name,
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: DISCRETE_PARAMETERS,
        result: Type::Expression,
        lazy,
        cacheable: false,
        claim: Claim::None {
            reason: "Returns an exact value when decided, otherwise retains the bound operation.",
        },
        certificate: Certification::None {
            reason: "No independent checker for discrete sums or products yet.",
        },
        documentation,
    }
}

const FIELD_PARAMETERS: &[Parameter] = &[
    Parameter::required(
        "expression",
        Type::Expression,
        "The field to differentiate.",
    ),
    Parameter::option(
        "variables",
        Type::Optional(&Type::List(&Type::Expression)),
        DefaultValue::Nothing,
        "The ordered Cartesian variables; required when a coordinate system cannot be inferred.",
    ),
];

const fn field_operation(
    name: &'static str,
    result: Type,
    documentation: &'static str,
) -> Operation {
    Operation {
        name,
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: FIELD_PARAMETERS,
        result,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Combines scalar partial derivatives in the standard frame.",
        },
        certificate: Certification::None {
            reason: "There is no separate checker for the combined result.",
        },
        documentation,
    }
}

pub const OPERATIONS: &[Operation] = &[
    field_operation(
        "gradient",
        Type::Covector,
        "Returns the covector of Cartesian partial derivatives of a scalar field.",
    ),
    field_operation(
        "divergence",
        Type::Expression,
        "Returns the sum of diagonal Cartesian partial derivatives of a vector field.",
    ),
    field_operation(
        "curl",
        Type::Expression,
        "Returns the Cartesian curl: a scalar in 2D or a vector in 3D.",
    ),
    field_operation(
        "laplacian",
        Type::Expression,
        "Returns the Cartesian Laplacian of a scalar or vector field.",
    ),
    discrete(
        "sum",
        "Sums this expression over a countable set or inclusive integer range.",
        LazyForm::DeferredByDefault,
    ),
    discrete(
        "product",
        "Multiplies this expression over a countable set or inclusive integer range.",
        LazyForm::Yes,
    ),
    evidence_property(
        "no_limit.left",
        Type::Optional(&Type::Expression),
        "The limit from the left, or None without one-sided evidence.",
    ),
    evidence_property(
        "no_limit.right",
        Type::Optional(&Type::Expression),
        "The limit from the right, or None without one-sided evidence.",
    ),
    evidence_property(
        "no_limit.bounds",
        Type::Optional(&Type::List(&Type::Expression)),
        "The lower and upper oscillation bounds, or None without oscillation evidence.",
    ),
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
            statement: "Wherever `expression` is differentiable `order` times in `variable` (complex-differentiable; for a real `variable`, along the reals; a call variable such as `q(t)` is replaced by a fresh symbol, differentiated with respect to, and put back), the result equals that derivative, with undefined functions differentiated by the chain rule through `derivative_of(f, i)` heads (mixed partials taken to commute); it keeps the guards of `expression`, adds a guard for every requirement of a dropped term, and adds a guard for every rule that holds only off a branch cut (`¬(w ∈ NonpositiveReals)` for `log`, non-integer and varying powers, `phase`, and the inverse functions; `x > 0 ∨ y ≠ 0` for `arctan_xy(y, x)`), omitted where the facts prove it or the path stays on the real line (a real argument along a real variable); where a guard fails nothing is claimed, and where the derivative does not exist (a zero of a root's argument) nothing is claimed either. A piecewise value is differentiated branch by branch, each branch keeping its own requirements and cut guards; nothing is claimed on the boundary of a condition that mentions `variable`, where the chosen branch's derivative may differ from the value's.",
        },
        certificate: Certification::Kind {
            kind: "derivative",
            checker: "taylor_at_points",
        },
        documentation: "Returns the derivative of this expression with respect to `variable`, `order` times.",
    },
    Operation {
        name: "hessian",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The finite scalar expression to differentiate.",
            ),
            Parameter::required(
                "variables",
                Type::ExpressionOrTuple,
                "A fixed-size vector symbol or ordered sequence of scalar symbols, one row and column per coordinate.",
            ),
        ],
        result: Type::Matrix,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Returns exact second derivatives on the domain where the derivative rules hold, retaining their guards.",
        },
        certificate: Certification::None {
            reason: "There is no independent Hessian checker yet.",
        },
        documentation: "Returns the symmetric Hessian matrix. If the engine cannot establish agreement of the two orders of mixed differentiation, it declines rather than assuming symmetry.",
    },
    Operation {
        name: "jacobian",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "matrix",
                Type::Expression,
                "A Vector, or an explicit matrix with one column or one row.",
            ),
            Parameter::required(
                "variables",
                Type::ExpressionOrTuple,
                "An ordered sequence of scalar variables (including independent calls such as `q(t)`) or a vector symbol of known dimension. Each variable gives one column.",
            ),
        ],
        result: Type::Matrix,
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
    Operation {
        name: "series_expansion",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The expression to expand."),
            Parameter::required("variable", Type::Expression, "The symbol to expand in."),
            Parameter::keyword(
                "at",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The point to expand around (default 0), or `infinity` or `-infinity` for an asymptotic expansion along the reals in powers of `1/variable`.",
            ),
            Parameter::keyword(
                "up_to",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The highest power to keep, inclusive: an integer, or a rational for Puiseux terms. Pass `infinity` for coefficients on demand. Omitting the order raises.",
            ),
            Parameter::keyword(
                "side",
                Type::Choice(&["both", "left", "right"]),
                DefaultValue::Choice("both"),
                "Which side of `at` the expansion holds on: \"both\" (a neighborhood; along the reals for a real variable), \"right\" (values above `at`, in powers of `x - at`), or \"left\" (values below `at`, in powers of `at - x`).",
            ),
        ],
        result: Type::SeriesExpansion,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "series_expansion",
            statement: "With `t = variable - at` (`at - variable` for side \"left\", `1/variable` at `infinity`, `-1/variable` at `-infinity`, where `t → 0` through positive reals), the result `Σ c_k·t^(e_k) + O(t^N·|log t|^L)` states that `expression - Σ c_k·t^(e_k)` divided by `t^N·|log t|^L` stays bounded as `t → 0` (through positive reals on one side, through a punctured neighborhood for \"both\"; along the reals for a real variable), where the result's guards hold; powers are principal, and coefficients may contain `log t`. Formulas that hold only off a branch cut carry the cut guard `¬(c ∈ NonpositiveReals)` on the value `c` at the point, omitted where the facts prove it or the path stays on the real line with real coefficients; an expansion at a branch point that depends on the side raises instead.",
        },
        certificate: Certification::Kind {
            kind: "series_expansion",
            checker: "taylor_coefficients",
        },
        documentation: "Returns the series expansion of this expression in `variable` around `at`, with its big-O remainder: Taylor, Laurent, and Puiseux terms through the power `up_to`.",
    },
    Operation {
        name: "without_big_o",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "series",
            Type::SeriesExpansion,
            "A series expansion.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: SERIES_READING,
        },
        certificate: Certification::None {
            reason: SERIES_NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the known terms of this series expansion as an expression, dropping its big-O remainder on purpose.",
    },
    Operation {
        name: "big_o",
        area: Area::Calculus,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "series",
            Type::SeriesExpansion,
            "A series expansion.",
        )],
        result: Type::SeriesExpansion,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: SERIES_READING,
        },
        certificate: Certification::None {
            reason: SERIES_NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the big-O remainder of this series expansion, such as O(x⁶): the asymptotic order of the terms not kept, not an error bound at a point.",
    },
    Operation {
        name: "up_to",
        area: Area::Calculus,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "series",
            Type::SeriesExpansion,
            "A series expansion.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: SERIES_READING,
        },
        certificate: Certification::None {
            reason: SERIES_NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the inclusive cutoff of this series expansion: the highest power whose coefficient is known.",
    },
    Operation {
        name: "general_term",
        area: Area::Calculus,
        style: CallStyle::Property,
        parameters: &[Parameter::required(
            "series",
            Type::SeriesExpansion,
            "The infinite series expansion.",
        )],
        result: Type::Optional(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "series_general_term",
            statement: "When present, the expression gives the term in a fresh natural-number summation index.",
        },
        certificate: Certification::None {
            reason: "The finite Taylor coefficient checker does not check a complete formula in the index.",
        },
        documentation: "The general term of an infinite series, when known.",
    },
    Operation {
        name: "series_add",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("series", Type::SeriesExpansion, "The first expansion."),
            Parameter::required(
                "other",
                Type::SeriesExpansion,
                "An expansion in the same coordinate.",
            ),
        ],
        result: Type::SeriesExpansion,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Combines stored coefficients and propagates the input remainder bounds.",
        },
        certificate: Certification::None {
            reason: "There is no separate arithmetic certificate for stored series.",
        },
        documentation: "Returns the sum of the expansions, keeping only coefficients determined by the input precision.",
    },
    Operation {
        name: "series_multiply",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("series", Type::SeriesExpansion, "The first expansion."),
            Parameter::required(
                "other",
                Type::SeriesExpansion,
                "An expansion in the same coordinate.",
            ),
        ],
        result: Type::SeriesExpansion,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Combines stored coefficients and propagates the input remainder bounds.",
        },
        certificate: Certification::None {
            reason: "There is no separate arithmetic certificate for stored series.",
        },
        documentation: "Returns the product of the expansions, keeping only coefficients determined by the input precision.",
    },
    Operation {
        name: "coefficient_of",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "series",
                Type::Expression,
                "A series expansion or polynomial.",
            ),
            Parameter::required(
                "power",
                Type::Expression,
                "A power of the expansion variable `t`, such as `x**3`, `x**Rational(1, 2)`, or `1` (with `t = x - a` at a point `a`).",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: SERIES_READING,
        },
        certificate: Certification::None {
            reason: SERIES_NOTHING_TO_CERTIFY,
        },
        documentation: "Returns the coefficient of `power` in this series expansion: zero for a power below the remainder that does not occur; raises for a power at or beyond the remainder, where the coefficient is not known.",
    },
    Operation {
        name: "limit",
        area: Area::Calculus,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The expression whose limit to take.",
            ),
            Parameter::required(
                "variable",
                Type::Expression,
                "The symbol that moves; its domain matters: a real variable approaches along the reals, an integer one gives the limit of a sequence.",
            ),
            Parameter::keyword(
                "to",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The point approached: a value, `infinity`, or `-infinity`. Required.",
            ),
            Parameter::keyword(
                "side",
                Type::Choice(&["both", "left", "right"]),
                DefaultValue::Choice("both"),
                "Which side to approach from: \"both\" (the two-sided limit: along the reals for a real variable, through a punctured neighborhood for a complex one), \"left\" (from below), or \"right\" (from above).",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "limit",
            statement: "The result is the limit of `expression` as `variable` tends to `to` from `side` (through values where `expression` is defined; along the reals at `infinity` and `-infinity` and for one-sided limits; through a punctured neighborhood for \"both\" and a complex variable): a finite value, `infinity` or `-infinity` (the values tend to that infinity in the extended reals), or `complex_infinity` (the modulus tends to infinity, no direction claimed). `no_limit(expression, variable, to[, side], evidence)` states that the limit does not exist: `one_sided_limits(left, right)` gives two different one-sided limits, `oscillation_bounds(low, high)` that every value between the bounds is approached arbitrarily close to the point. A piecewise value holds branch by branch: each branch's value is the limit where its condition holds, and an otherwise branch `limit(...)` claims nothing. The unevaluated `limit(expression, variable, to[, side])` claims nothing. For an integer `variable`, the limit of the sequence; a function limit that does not exist is never reported for a sequence.",
        },
        certificate: Certification::Kind {
            kind: "limit",
            checker: "limit_leading_terms",
        },
        documentation: "Returns the limit of this expression as `variable` approaches `to`: a value, an infinity, a piecewise value when a parameter's sign decides it, `no_limit(...)` when the limit provably does not exist, or the unevaluated `limit(...)` when no method decides it.",
    },
];

/// Reading a series value asserts nothing new.
const SERIES_READING: &str = "Reads part of a series value that `series_expansion` produced; the value's own claim covers it.";
const SERIES_NOTHING_TO_CERTIFY: &str =
    "A structural reading: the series value's certificate covers it.";
