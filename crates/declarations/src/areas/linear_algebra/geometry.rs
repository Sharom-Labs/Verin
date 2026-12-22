use crate::*;

const VECTOR: Parameter = Parameter::required("vector", Type::Vector, "A vector.");
const OTHER: Parameter = Parameter::required("other", Type::Vector, "The second vector.");
const IN_FRAME: Parameter = Parameter::option(
    "frame",
    Type::Optional(&Type::Frame),
    DefaultValue::Nothing,
    "The frame; defaults to Frame.world.",
);
const FRAME_KEYWORD: Parameter = Parameter {
    keyword_only: true,
    ..IN_FRAME
};
const COORDINATES: Type = Type::List(&Type::Expression);
const ARGUMENTS: Parameter = Parameter::variadic(
    "components",
    &Type::Expression,
    "The ordered scalar components.",
);

const fn operation(
    name: &'static str,
    style: CallStyle,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    const REASON: &str = "The result is built directly from the input components.";
    Operation {
        name,
        area: Area::LinearAlgebra,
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
        "frame.world",
        CallStyle::ClassConstant {
            on: Type::Frame,
            python: "world",
        },
        &[],
        Type::Frame,
        "The standard coordinate frame.",
    ),
    operation(
        "vector",
        CallStyle::Constructor { on: Type::Vector },
        &[ARGUMENTS, FRAME_KEYWORD],
        Type::Vector,
        "Constructs a vector in the given frame.",
    ),
    operation(
        "point",
        CallStyle::Constructor { on: Type::Point },
        &[ARGUMENTS, FRAME_KEYWORD],
        Type::Point,
        "Constructs a point in the given frame.",
    ),
    operation(
        "vector.components",
        CallStyle::Method,
        &[VECTOR, IN_FRAME],
        COORDINATES,
        "Returns the vector's components in the given frame.",
    ),
    operation(
        "point.coordinates",
        CallStyle::Method,
        &[
            Parameter::required("point", Type::Point, "A point."),
            IN_FRAME,
        ],
        COORDINATES,
        "Returns the point's coordinates in the given frame.",
    ),
    operation(
        "vector.dimension",
        CallStyle::Property,
        &[VECTOR],
        Type::Expression,
        "The number of components of the vector, possibly symbolic.",
    ),
    operation(
        "vector.component",
        CallStyle::Index,
        &[
            VECTOR,
            Parameter::required("index", Type::Integer, "A zero-based index in Frame.world."),
        ],
        Type::Expression,
        "Returns a single component in the standard frame.",
    ),
    operation(
        "vector.dot",
        CallStyle::Method,
        &[VECTOR, OTHER],
        Type::Expression,
        "Returns the bilinear dot product, without conjugation.",
    ),
    operation(
        "vector.cross",
        CallStyle::Method,
        &[VECTOR, OTHER],
        Type::Vector,
        "Returns the right-handed cross product of two 3D vectors.",
    ),
    operation(
        "vector.norm",
        CallStyle::Method,
        &[
            VECTOR,
            Parameter::keyword(
                "p",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The exponent, at least one, or infinity. Defaults to two.",
            ),
            FRAME_KEYWORD,
        ],
        Type::Expression,
        "Returns the Euclidean norm, or the specified p-norm in the given frame.",
    ),
];
