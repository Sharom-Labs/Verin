use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
    name: "simplify",
    area: Area::Simplification,
    style: CallStyle::Method,
    parameters: &[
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
    ],
    result: Type::Expression,
    lazy: LazyForm::Yes,
    cacheable: false,
    claim: Claim::Kind {
        kind: "equivalence",
        statement: "The result equals `expression` wherever `expression` is defined, and keeps its conditions: where a rewrite would define the result at more points, the result carries the lost definedness as a guard. It is never larger by the size measure.",
    },
    certificate: Certification::Kind {
        kind: "rewrite_chain",
        checker: "rewrite_chain",
    },
    documentation: "Returns a simpler expression equal to this one.",
}];
