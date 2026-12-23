use crate::*;

const CURVE: Parameter = Parameter::required("curve", Type::Curve, "An oriented curve.");
const COMPONENTS: Type = Type::List(&Type::Expression);

const fn operation(
    name: &'static str,
    style: CallStyle,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    const REASON: &str =
        "Constructs an oriented geometry value or delegates its pullback to definite integration.";
    Operation {
        name,
        area: Area::Calculus,
        style,
        parameters,
        result,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None { reason: REASON },
        certificate: Certification::None { reason: REASON },
        documentation,
    }
}

pub(crate) const OPERATIONS: &[Operation] = &[
    operation(
        "curve.parametric",
        CallStyle::Static { on: Type::Curve },
        &[
            Parameter::required(
                "parameter",
                Type::Expression,
                "The real curve parameter, bound only in the components.",
            ),
            Parameter::required(
                "components",
                COMPONENTS,
                "The Cartesian world-frame components of the curve.",
            ),
            Parameter::required_keyword(
                "over",
                COMPONENTS,
                "Two finite real endpoints ordered from start to finish.",
            ),
        ],
        Type::Curve,
        "Creates a parametric curve in the direction of increasing parameter.",
    ),
    operation(
        "curve.reversed",
        CallStyle::Method,
        &[CURVE],
        Type::Curve,
        "Traverses the same curve in the opposite direction.",
    ),
    operation(
        "vector.line_integral",
        CallStyle::Method,
        &[
            Parameter::required(
                "vector",
                Type::Vector,
                "A constant vector or a Cartesian vector field.",
            ),
            Parameter::required_keyword("along", Type::Curve, "The oriented integration path."),
        ],
        Type::Expression,
        "Integrates the tangential pullback of the vector field. An unproved path condition leaves the integral unevaluated.",
    ),
];
