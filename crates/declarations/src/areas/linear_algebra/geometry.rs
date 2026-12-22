use crate::*;

const VECTOR: Parameter = Parameter::required("vector", Type::Vector, "A vector.");
const POINT: Parameter = Parameter::required("point", Type::Point, "A point.");
const OTHER_POINT: Parameter = Parameter::required("other", Type::Point, "The second point.");
const AT: Parameter = Parameter::keyword(
    "at",
    Type::Optional(&Type::Point),
    DefaultValue::Nothing,
    "The vertex for an angle between two points.",
);
const SIGNED: Parameter = Parameter::keyword(
    "signed",
    Type::Bool,
    DefaultValue::Bool(false),
    "Whether to return an oriented angle.",
);
const AXIS: Parameter = Parameter::keyword(
    "axis",
    Type::Optional(&Type::Vector),
    DefaultValue::Nothing,
    "The orientation axis for a signed angle in three dimensions.",
);
const T: Parameter = Parameter::required(
    "t",
    Type::Expression,
    "The interpolation parameter; may extrapolate outside zero to one.",
);
const F: Parameter = Parameter::required(
    "f",
    Type::Function,
    "The scalar function applied to each component.",
);
const WITH_INDEX: Parameter = Parameter::keyword(
    "with_index",
    Type::Bool,
    DefaultValue::Bool(false),
    "Whether to pass the zero-based index as the second function argument.",
);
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
    operation(
        "vector.inner",
        CallStyle::Method,
        &[VECTOR, OTHER],
        Type::Expression,
        "Returns the inner product, conjugating the first vector.",
    ),
    operation(
        "vector.outer",
        CallStyle::Method,
        &[VECTOR, OTHER],
        Type::Matrix,
        "Returns the bilinear outer product in the standard frame.",
    ),
    operation(
        "vector.normalize",
        CallStyle::Method,
        &[VECTOR],
        Type::Vector,
        "Returns the unit vector in this direction.",
    ),
    operation(
        "vector.filled",
        CallStyle::Static { on: Type::Vector },
        &[
            Parameter::required("value", Type::Expression, "The repeated component."),
            Parameter::required("dimension", Type::Integer, "The number of copies."),
            FRAME_KEYWORD,
        ],
        Type::Vector,
        "Returns a vector with every component set to the given value.",
    ),
    operation(
        "vector.angle_to",
        CallStyle::Method,
        &[VECTOR, OTHER, AT, SIGNED, AXIS],
        Type::Expression,
        "Returns the angle from this nonzero real vector to another.",
    ),
    operation(
        "point.angle_to",
        CallStyle::Method,
        &[POINT, OTHER_POINT, AT, SIGNED, AXIS],
        Type::Expression,
        "Returns the angle from this point to another about the given vertex.",
    ),
    operation(
        "point.distance",
        CallStyle::Method,
        &[POINT, OTHER_POINT],
        Type::Expression,
        "Returns the Euclidean distance between two points.",
    ),
    operation(
        "point.midpoint",
        CallStyle::Method,
        &[POINT, OTHER_POINT],
        Type::Point,
        "Returns the point halfway between two points.",
    ),
    operation(
        "point.lerp",
        CallStyle::Method,
        &[POINT, OTHER_POINT, T],
        Type::Point,
        "Returns the affine interpolation between two points.",
    ),
    operation(
        "vector.lerp",
        CallStyle::Method,
        &[VECTOR, OTHER, T],
        Type::Vector,
        "Returns the linear interpolation between two vectors.",
    ),
    operation(
        "point.apply_each",
        CallStyle::Method,
        &[POINT, F, FRAME_KEYWORD, WITH_INDEX],
        Type::Point,
        "Applies the given scalar function to each coordinate in the frame.",
    ),
    operation(
        "vector.apply_each",
        CallStyle::Method,
        &[VECTOR, F, FRAME_KEYWORD, WITH_INDEX],
        Type::Vector,
        "Applies the given scalar function to each component in the frame.",
    ),
];
