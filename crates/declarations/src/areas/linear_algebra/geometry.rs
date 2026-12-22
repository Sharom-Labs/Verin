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

const FRAME: Parameter = Parameter::required("frame", Type::Frame, "A coordinate frame.");
const ROTATION: Parameter = Parameter::required("rotation", Type::Rotation, "A rotation.");
const RIGID: Parameter =
    Parameter::required("transform", Type::RigidTransform, "A rigid transform.");
const N: Parameter = Parameter::required("n", Type::Integer, "A positive dimension.");
const VALUE: Parameter =
    Parameter::required("value", Type::Expression, "A point, vector or covector.");
const ANGLE: Parameter = Parameter::required("angle", Type::Expression, "A real angle in radians.");
const ST_ROTATION: CallStyle = CallStyle::Static { on: Type::Rotation };
const ST_RIGID: CallStyle = CallStyle::Static {
    on: Type::RigidTransform,
};

pub(crate) const PLACEMENTS: &[Operation] = &[
    operation(
        "rotation.identity",
        ST_ROTATION,
        &[N],
        Type::Rotation,
        "Returns the identity rotation.",
    ),
    operation(
        "rotation.planar",
        ST_ROTATION,
        &[Parameter::required(
            "theta",
            Type::Expression,
            "A real angle in radians.",
        )],
        Type::Rotation,
        "Returns a counterclockwise planar rotation.",
    ),
    operation(
        "rotation.axis_angle",
        ST_ROTATION,
        &[
            Parameter::required("axis", Type::Vector, "A nonzero real axis."),
            ANGLE,
        ],
        Type::Rotation,
        "Rotates about an axis by the right-hand rule.",
    ),
    operation(
        "rotation.quaternion",
        ST_ROTATION,
        &[
            Parameter::required_keyword("w", Type::Expression, "The real scalar component."),
            Parameter::required_keyword("x", Type::Expression, "The x component."),
            Parameter::required_keyword("y", Type::Expression, "The y component."),
            Parameter::required_keyword("z", Type::Expression, "The z component."),
        ],
        Type::Rotation,
        "Returns the rotation of a nonzero quaternion.",
    ),
    operation(
        "rotation.euler",
        ST_ROTATION,
        &[
            Parameter::required(
                "sequence",
                Type::Text,
                "The ordered sequence of axis letters.",
            ),
            Parameter::required(
                "angles",
                Type::List(&Type::Expression),
                "One angle per axis.",
            ),
            Parameter::required_keyword(
                "axes",
                Type::Choice(&["moving", "fixed"]),
                "Whether axes move with earlier rotations.",
            ),
        ],
        Type::Rotation,
        "Returns a rotation from successive Euler angles.",
    ),
    operation(
        "rotation.from_to",
        ST_ROTATION,
        &[
            Parameter::required("u", Type::Vector, "The initial direction."),
            Parameter::required(
                "v",
                Type::Vector,
                "The final direction, not opposite to the initial one.",
            ),
        ],
        Type::Rotation,
        "Returns the shortest rotation between two directions.",
    ),
    operation(
        "rotation.matrix",
        ST_ROTATION,
        &[Parameter::required(
            "matrix",
            Type::Matrix,
            "An orthogonal real matrix of determinant one.",
        )],
        Type::Rotation,
        "Validates and wraps a rotation matrix.",
    ),
    operation(
        "rotation.inverse",
        CallStyle::Method,
        &[ROTATION],
        Type::Rotation,
        "Reverses the rotation.",
    ),
    operation(
        "rotation.to_matrix",
        CallStyle::Method,
        &[ROTATION],
        Type::Matrix,
        "Returns the rotation matrix.",
    ),
    operation(
        "rotation.linear",
        CallStyle::Property,
        &[ROTATION],
        Type::Matrix,
        "The linear part of the rotation.",
    ),
    operation(
        "rotation_apply",
        CallStyle::Callable,
        &[ROTATION, VALUE],
        Type::Expression,
        "Applies the rotation.",
    ),
    operation(
        "rigid_transform",
        CallStyle::Constructor {
            on: Type::RigidTransform,
        },
        &[
            Parameter::required_keyword("rotation", Type::Rotation, "The orientation."),
            Parameter::required_keyword(
                "translation",
                Type::Vector,
                "The displacement after rotation.",
            ),
        ],
        Type::RigidTransform,
        "Constructs a rotation followed by a translation.",
    ),
    operation(
        "rigid_transform.identity",
        ST_RIGID,
        &[N],
        Type::RigidTransform,
        "Returns the identity rigid transform.",
    ),
    operation(
        "rigid_transform.inverse",
        CallStyle::Method,
        &[RIGID],
        Type::RigidTransform,
        "Reverses the rigid transform.",
    ),
    operation(
        "rigid_transform_apply",
        CallStyle::Callable,
        &[RIGID, VALUE],
        Type::Expression,
        "Applies the transform; only points receive the translation.",
    ),
    operation(
        "rigid_transform.rotation",
        CallStyle::Property,
        &[RIGID],
        Type::Rotation,
        "The rotation of the transform.",
    ),
    operation(
        "rigid_transform.translation",
        CallStyle::Property,
        &[RIGID],
        Type::Vector,
        "The translation of the transform.",
    ),
    operation(
        "frame",
        CallStyle::Constructor { on: Type::Frame },
        &[
            Parameter::required("name", Type::Text, "The name of the child frame."),
            Parameter::keyword(
                "parent",
                Type::Optional(&Type::Frame),
                DefaultValue::Nothing,
                "The parent frame; defaults to Frame.world.",
            ),
            Parameter::keyword(
                "pose",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "The rigid pose mapping child coordinates into the parent.",
            ),
        ],
        Type::Frame,
        "Constructs a named child frame.",
    ),
    operation(
        "frame.parent",
        CallStyle::Property,
        &[FRAME],
        Type::Optional(&Type::Frame),
        "The parent, or none for the world frame.",
    ),
    operation(
        "frame.ancestors",
        CallStyle::Method,
        &[FRAME],
        Type::List(&Type::Frame),
        "Returns the parent chain, nearest first.",
    ),
    operation(
        "frame.pose_in",
        CallStyle::Method,
        &[
            FRAME,
            Parameter::required("other", Type::Frame, "The destination frame."),
        ],
        Type::RigidTransform,
        "Maps coordinates in this frame to coordinates in the destination frame.",
    ),
    operation(
        "frame.origin",
        CallStyle::Property,
        &[FRAME],
        Type::Point,
        "The origin of the frame.",
    ),
    operation(
        "frame.axis",
        CallStyle::Method,
        &[
            FRAME,
            Parameter::required("i", Type::Integer, "The zero-based axis index."),
        ],
        Type::Vector,
        "Returns the indicated unit axis.",
    ),
    operation(
        "frame.x_axis",
        CallStyle::Property,
        &[FRAME],
        Type::Vector,
        "The frame's first unit axis.",
    ),
    operation(
        "frame.y_axis",
        CallStyle::Property,
        &[FRAME],
        Type::Vector,
        "The frame's second unit axis.",
    ),
    operation(
        "frame.z_axis",
        CallStyle::Property,
        &[FRAME],
        Type::Vector,
        "The frame's third unit axis.",
    ),
];
