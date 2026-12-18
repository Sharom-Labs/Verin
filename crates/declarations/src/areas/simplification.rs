use crate::*;

const SIMPLIFY_PARAMETERS: [Parameter; 6] = [
    Parameter::required(
        "expression",
        Type::Expression,
        "The expression to simplify.",
    ),
    Parameter::keyword(
        "method",
        Type::Optional(&Type::List(&Type::Text)),
        DefaultValue::Nothing,
        "The methods to use: family names (`\"rational\"`, `\"terms\"`, `\"powers\"`, `\"logs\"`, `\"trig\"`) select every method of the family, dotted names (`\"trig.matching\"`) one. Absent, or `\"auto\"`, selects every built-in method. Order and overlap do not matter.",
    ),
    Parameter::keyword(
        "method_exclude",
        Type::Optional(&Type::List(&Type::Text)),
        DefaultValue::Nothing,
        "Methods to remove from the selection, named as in `method`; the exclusion wins.",
    ),
    Parameter::keyword(
        "strategy",
        Type::Choice(&["passes", "search"]),
        DefaultValue::Choice("passes"),
        "`\"passes\"` repeats cheap passes until nothing shrinks (idempotent); `\"search\"` then also tries rewrites that first make the expression larger, keeping the best few forms, within the budget.",
    ),
    Parameter::keyword(
        "budget",
        Type::Optional(&Type::Budget),
        DefaultValue::Nothing,
        "Work units, a timedelta, or a dict with work and time limits (in C, pass time in seconds). Absent, the work budget grows with the input. When either limit is reached, returns the best form found so far.",
    ),
    Parameter::keyword(
        "cost",
        Type::Optional(&Type::Cost),
        DefaultValue::Nothing,
        "Nonnegative per-function weights merged with the operation count, or a callable giving a nonnegative integer cost for the whole expression.",
    ),
];

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "simplify",
        area: Area::Simplification,
        style: CallStyle::Method,
        parameters: &SIMPLIFY_PARAMETERS,
        result: Type::Expression,
        lazy: LazyForm::Yes,
        cacheable: true,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: "The result equals `expression` wherever `expression` is defined, and keeps its conditions: where a rewrite would define the result at more points, the result carries the lost definedness as a guard. It is never larger by the size measure.",
        },
        certificate: Certification::Kind {
            kind: "rewrite_chain",
            checker: "rewrite_chain",
        },
        documentation: "Returns a simpler expression equal to this one.",
    },
    Operation {
        name: "simplify.report",
        area: Area::Simplification,
        style: CallStyle::Method,
        parameters: &[
            SIMPLIFY_PARAMETERS[0],
            SIMPLIFY_PARAMETERS[1],
            SIMPLIFY_PARAMETERS[2],
            SIMPLIFY_PARAMETERS[3],
            SIMPLIFY_PARAMETERS[4],
            SIMPLIFY_PARAMETERS[5],
            Parameter::keyword(
                "minimum_evidence",
                Type::Optional(&Type::Choice(&[
                    "proved",
                    "checked",
                    "inconclusive",
                    "unsupported",
                ])),
                DefaultValue::Nothing,
                "The weakest independent check to accept. Omit to return the trace without evidence.",
            ),
        ],
        result: Type::Report,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: "The report's result is a simplification of its input, with the same domain of definition.",
        },
        certificate: Certification::None {
            reason: "The result's evidence is supplied by the same checker as simplify; the trace itself is diagnostic.",
        },
        documentation: "Simplify and report the steps, the budget outcome, and optionally independent evidence.",
    },
];
