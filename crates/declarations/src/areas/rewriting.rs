use crate::*;

const DOMAIN: Parameter = Parameter::keyword(
    "domain",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "The placeholder matches only pieces provably in this set; `Complexes` unless `matches` is given.",
);
const MATCHES: Parameter = Parameter::keyword(
    "matches",
    Type::Optional(&Type::PatternMatch),
    DefaultValue::Nothing,
    "Restricts by head (such as `sin`) or kind (such as `Matrix`). Native calls use the `matrix` function value for the matrix kind.",
);
const DEFAULT: Parameter = Parameter::keyword(
    "default",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "The value taken when the piece is absent, as in Rubi's `a_.`.",
);

const NO_CLAIM: &str = "Builds a pattern piece; a placeholder means nothing until a rule binds it.";
const NO_CERTIFICATE: &str = "There is no claim to certify.";

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "sequence_pattern_variable",
        area: Area::Rewriting,
        style: CallStyle::Constructor {
            on: Type::SequencePatternVariable,
        },
        parameters: &[
            Parameter::required(
                "name",
                Type::Text,
                "The placeholder's name, unique within a rule.",
            ),
            Parameter::keyword(
                "minimum",
                Type::Integer,
                DefaultValue::Integer(0),
                "Use 0 to allow an empty run or 1 to require at least one argument.",
            ),
        ],
        result: Type::SequencePatternVariable,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: NO_CLAIM },
        certificate: Certification::None {
            reason: NO_CERTIFICATE,
        },
        documentation: "A pattern placeholder for a consecutive run of arguments, spliced when the rule is applied.",
    },
    Operation {
        name: "function.from_table",
        area: Area::Rewriting,
        style: CallStyle::Static { on: Type::Function },
        parameters: &[Parameter::required(
            "table",
            Type::Mapping(&Type::List(&Type::Expression), &Type::Expression),
            "A nonempty mapping from exact argument tuples of one arity to expression values.",
        )],
        result: Type::Function,
        lazy: LazyForm::No,
        cacheable: true,
        claim: Claim::None {
            reason: "Defines a function by its exact entries.",
        },
        certificate: Certification::None {
            reason: NO_CERTIFICATE,
        },
        documentation: "Build a pure lookup function. A call with no exact table key remains unevaluated.",
    },
    Operation {
        name: "hold",
        area: Area::Rewriting,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The piece to leave uncombined.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Constructs a hold, an identity used to preserve form rather than a new mathematical result.",
        },
        certificate: Certification::None {
            reason: "This is representation only; a hold is Lean's identity function.",
        },
        documentation: "Marks a piece to leave uncombined, without changing its mathematical value.",
    },
    Operation {
        name: "pattern_variable",
        area: Area::Rewriting,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required(
                "name",
                Type::Text,
                "The placeholder's name, unique within a rule.",
            ),
            DOMAIN,
            MATCHES,
            DEFAULT,
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: NO_CLAIM },
        certificate: Certification::None {
            reason: NO_CERTIFICATE,
        },
        documentation: "Returns a placeholder for patterns, never registered as a workspace name.",
    },
    Operation {
        name: "pattern_variables",
        area: Area::Rewriting,
        style: CallStyle::Function,
        parameters: &[
            Parameter::required(
                "names",
                Type::Text,
                "Names separated by spaces or commas, such as `a b`.",
            ),
            DOMAIN,
            MATCHES,
            DEFAULT,
        ],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: NO_CLAIM },
        certificate: Certification::None {
            reason: NO_CERTIFICATE,
        },
        documentation: "Returns several placeholders at once, all with the same options.",
    },
    Operation {
        name: "rule",
        area: Area::Rewriting,
        style: CallStyle::Constructor { on: Type::Rule },
        parameters: &[
            Parameter::required(
                "pattern",
                Type::Expression,
                "What the rule matches; its placeholders are bound by the rule.",
            ),
            Parameter::required_keyword(
                "becomes",
                Type::Expression,
                "What a match is replaced by.",
            ),
            Parameter::keyword(
                "where",
                Type::Optional(&Type::Condition),
                DefaultValue::Nothing,
                "The rule fires only where this is proved.",
            ),
        ],
        result: Type::Rule,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A rule states nothing by being built; `as_equation` says what it would mean.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; applying the rule makes results conditional on it.",
        },
        documentation: "Returns the rule that rewrites `pattern` to `becomes` under the given condition.",
    },
    Operation {
        name: "as_equation",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "rule",
            Type::Rule,
            "The rule to state.",
        )],
        result: Type::Condition,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "It states what the rule would mean without asserting that it is true.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; proving the equation is the user's choice.",
        },
        documentation: "Returns the conditional equation the rule stands for, for all values of its placeholders.",
    },
    Operation {
        name: "replace_matching",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The expression to rewrite."),
            Parameter::required(
                "pattern",
                Type::List(&Type::Expression),
                "Rules tried in order, or one pattern when `becomes` is given.",
            ),
            Parameter::keyword(
                "becomes",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "With a pattern in `pattern`: what each match is replaced by.",
            ),
            Parameter::keyword(
                "where",
                Type::Optional(&Type::Condition),
                DefaultValue::Nothing,
                "With `becomes`: replace only where this is proved.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: false,
        claim: Claim::Kind {
            kind: "equivalence_given_rules",
            statement: "The result equals `expression` wherever `expression` is defined, given the equations of the rules in `pattern`.",
        },
        certificate: Certification::Kind {
            kind: "rewrite_chain",
            checker: "rewrite_chain",
        },
        documentation: "Returns this expression with every match of the rules rewritten, recording one step per rewrite.",
    },
    Operation {
        name: "free_symbols",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to read.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of the expression: which symbols occur in it outside the binders that bind them.",
        },
        certificate: Certification::None {
            reason: "There is no mathematical claim to certify; property tests check it against substitution.",
        },
        documentation: "Returns the symbols this expression depends on, in canonical order, leaving out those bound by `for_all` and `exists`.",
    },
    Operation {
        name: "is_complete",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The answer to read.",
        )],
        result: Type::Bool,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural reading of the expression: whether an operation's unevaluated result occurs in it.",
        },
        certificate: Certification::None {
            reason: "There is no mathematical claim to certify.",
        },
        documentation: "Returns whether this answer is complete: no part of it, in any branch of a piecewise value, is an operation's unevaluated result (such as an integral no method could find).",
    },
    Operation {
        name: "incomplete_parts",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The answer to inspect.",
        )],
        result: Type::List(&Type::IncompletePart),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "This is structural inspection, not a mathematical claim.",
        },
        certificate: Certification::None {
            reason: "Reports the parts observed in the answer.",
        },
        documentation: "Lists each incomplete part, why it is incomplete, and what to try next.",
    },
    Operation {
        name: "describe",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The answer to describe.",
        )],
        result: Type::Text,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "This is structural inspection, not a mathematical claim.",
        },
        certificate: Certification::None {
            reason: "Reports the parts observed in the answer.",
        },
        documentation: "Describes this value as it is now: its kind, known domain and facts, guards, and any incomplete parts. This does not replay its history or certify it.",
    },
    Operation {
        name: "operation_count",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The expression to measure."),
            Parameter::keyword(
                "unique",
                Type::Bool,
                DefaultValue::Bool(false),
                "Count each distinct subexpression once instead of every occurrence.",
            ),
        ],
        result: Type::Integer,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A structural measure of the expression's size, by a documented convention.",
        },
        certificate: Certification::None {
            reason: "There is no mathematical claim to certify; property tests check its additivity.",
        },
        documentation: "Returns the number of arithmetic operations and function calls in this expression: `n - 1` for a sum of `n` terms or a product of `n` factors, one for each power or other call.",
    },
    Operation {
        name: "substitute",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The expression to substitute into.",
            ),
            Parameter::required(
                "replacements",
                Type::Mapping(&Type::Expression, &Type::Expression),
                "Symbols, or calls of undefined functions or their derivatives such as `f(t)` and `f′(t)` (each replaced whole), and the values that replace them, all at once.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: false,
        claim: Claim::Kind {
            kind: "substitution",
            statement: "The result is `expression` with every key of `replacements` replaced by its value at the same time, rebuilt through construction.",
        },
        certificate: Certification::None {
            reason: "Substitution is a structural rebuild whose only mathematics is construction, which records and certifies its own rules.",
        },
        documentation: "Returns this expression with symbols (or calls of undefined functions) replaced by values, all at once, so `{x: y, y: x}` swaps.",
    },
    Operation {
        name: "substitute_exact",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "The expression to substitute into.",
            ),
            Parameter::required(
                "replacements",
                Type::Mapping(&Type::Expression, &Type::Expression),
                "Subexpressions, matched literally as nodes, and the values that replace them, all at once.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: false,
        claim: Claim::Kind {
            kind: "substitution",
            statement: "The result is `expression` with every occurrence of each key of `replacements` replaced by its value at the same time, rebuilt through construction.",
        },
        certificate: Certification::None {
            reason: "Substitution is a structural rebuild whose only mathematics is construction, which records and certifies its own rules.",
        },
        documentation: "Returns this expression with exact subexpressions replaced by values, all at once, with no algebraic matching.",
    },
    Operation {
        name: "lift_repeated",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "expression",
            Type::Expression,
            "The expression to lift from; pass several in a tuple or matrix.",
        )],
        result: Type::List(&Type::Expression),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "lifted_definitions",
            statement: "The result is `[reduced, s1, v1, s2, v2, ...]` with fresh symbols `s1, s2, ...`, each `v` using only earlier symbols, and substituting the definitions into `reduced`, last first, gives `expression` exactly.",
        },
        certificate: Certification::Kind {
            kind: "lifted_definitions",
            checker: "substitute_back",
        },
        documentation: "Returns this expression with every repeated subexpression (and part of a sum or product shared by several) named by a fresh symbol, as the reduced expression followed by the definitions in dependency order.",
    },
];
