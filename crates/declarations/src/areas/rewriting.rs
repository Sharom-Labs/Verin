use crate::*;

const DOMAIN: Parameter = Parameter::keyword(
    "domain",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "The placeholder matches only pieces provably in this set; `Complexes` unless `matches` is given.",
);
const MATCHES: Parameter = Parameter::keyword(
    "matches",
    Type::Optional(&Type::Expression),
    DefaultValue::Nothing,
    "Restricts by head: a function such as `sin` matches only its calls.",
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
        style: CallStyle::Function,
        parameters: &[
            Parameter::required(
                "pattern",
                Type::Expression,
                "What the rule matches; its placeholders are bound by the rule.",
            ),
            Parameter::required("becomes", Type::Expression, "What a match is replaced by."),
            Parameter::keyword(
                "condition",
                Type::Optional(&Type::Condition),
                DefaultValue::Nothing,
                "The rule fires only where this is proved (`where=` in Python).",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A rule states nothing by being built; `as_equation` says what it would mean.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; applying the rule makes results conditional on it.",
        },
        documentation: "Returns the rule that rewrites `pattern` to `becomes` where `condition` holds.",
    },
    Operation {
        name: "as_equation",
        area: Area::Rewriting,
        style: CallStyle::Method,
        parameters: &[Parameter::required(
            "rule",
            Type::Expression,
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
                "rules",
                Type::List(&Type::Expression),
                "Rules tried in order, or one pattern when `becomes` is given.",
            ),
            Parameter::keyword(
                "becomes",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "With a pattern in `rules`: what each match is replaced by.",
            ),
            Parameter::keyword(
                "condition",
                Type::Optional(&Type::Condition),
                DefaultValue::Nothing,
                "With `becomes`: replace only where this is proved (`where=` in Python).",
            ),
            Parameter::keyword(
                "repeat",
                Type::Bool,
                DefaultValue::Bool(false),
                "Repeat passes until nothing changes.",
            ),
            Parameter::keyword(
                "order",
                Type::Choice(&["outermost", "innermost"]),
                DefaultValue::Choice("outermost"),
                "Try the whole first, or the parts first.",
            ),
            Parameter::keyword(
                "maximum_steps",
                Type::Integer,
                DefaultValue::Integer(10000),
                "The most rewrites in one call; more raises.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: false,
        claim: Claim::Kind {
            kind: "equivalence_given_rules",
            statement: "The result equals `expression` wherever `expression` is defined, given the equations of the rules in `rules`.",
        },
        certificate: Certification::Kind {
            kind: "rewrite_chain",
            checker: "rewrite_chain",
        },
        documentation: "Returns this expression with every match of the rules rewritten, recording one step per rewrite.",
    },
];
