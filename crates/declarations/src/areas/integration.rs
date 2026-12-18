use crate::*;

pub const OPERATIONS: &[Operation] = &[Operation {
    name: "integrate",
    area: Area::Integration,
    style: CallStyle::Method,
    parameters: &[
        Parameter::required("expression", Type::Expression, "The integrand."),
        Parameter::required(
            "variable",
            Type::Expression,
            "The bound symbol, or a tuple of bound symbols for a region integral. Other symbols are parameters.",
        ),
        Parameter::keyword(
            "method",
            Type::Choice(&["auto", "power_rule", "hermite", "risch", "rubi"]),
            DefaultValue::Choice("auto"),
            "How to integrate: `\"auto\"` tries every method; `\"power_rule\"` integrates term by term with the power rule (`c·xⁿ`, symbolic `n` split at `n = −1`); `\"hermite\"` integrates rational functions of the variable by Hermite reduction and the Rothstein–Trager logarithmic part; `\"risch\"` uses differential towers, including the rational base case; `\"rubi\"` applies Rubi's rules that Lean certifies in the variable's domain (OpenSymbolicRules), in order.",
        ),
        Parameter::keyword(
            "over",
            Type::Optional(&Type::ExpressionOrTuple),
            DefaultValue::Nothing,
            "An oriented pair of endpoints, a real interval (open or closed), or a set describing a region. Omit for an antiderivative.",
        ),
    ],
    result: Type::Expression,
    lazy: LazyForm::DeferredWithOption("over"),
    cacheable: true,
    claim: Claim::Kind {
        kind: "antiderivative",
        statement: "Without `over=`, wherever the result's guards hold and it is differentiable in `variable` (complex-differentiable; along the reals for a real `variable`), its derivative is `expression`; it keeps the guards of `expression` and carries every guard its derivative needs (branch cuts: `¬(w ∈ NonpositiveReals)`, dropped where the facts prove them or the path stays on the real line). Along a real `variable` with real parameters, logarithms of real arguments are `log(|u|)` and conjugate residues give arctangents. An answer that depends on the parameters is a piecewise value whose branches cover every input: special cases first, under conditions `c = 0`; where a case cannot be solved, the generic branch is guarded by `c ≠ 0` and the otherwise branch is the unevaluated `integral(expression, variable)`. A part no method integrates stays as `integral(part, variable)`, whose derivative is `part`; nothing is claimed on the boundary of a condition that mentions `variable`. With `over=`, a complete result is the integral on that region under its guards; divergence is a `NoLimit` outcome with endpoint evidence.",
    },
    certificate: Certification::Kind {
        kind: "antiderivative",
        checker: "taylor_at_points",
    },
    documentation: "Integrates this expression with respect to `variable`. With `over=`, returns a deferred definite integral; otherwise, finds an antiderivative. An unsolved integral stays unevaluated. A definite integral can be passed to `numeric()` for certified quadrature without evaluating its symbolic form.",
}];
