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
        "rigid_transform_translation_only",
        CallStyle::Protocol {
            python: "RigidTransform.translation",
        },
        &[Parameter::required(
            "displacement",
            Type::Vector,
            "The translation displacement.",
        )],
        Type::RigidTransform,
        "On the class, constructs a pure translation. On a transform instance, translation is the displacement.",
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

const AFFINE: Parameter =
    Parameter::required("transform", Type::AffineTransform, "An affine transform.");
const ABOUT: Parameter = Parameter::keyword(
    "about",
    Type::Optional(&Type::Point),
    DefaultValue::Nothing,
    "The fixed point; defaults to the origin.",
);
const SEQUENCE: Parameter = Parameter::required(
    "seq",
    Type::Text,
    "Three ordered axis letters, with distinct adjacent axes.",
);
const EULER_AXES: Parameter = Parameter::required_keyword(
    "axes",
    Type::Choice(&["moving", "fixed"]),
    "Whether the axes move with earlier rotations.",
);
const EXPRS: Type = Type::List(&Type::Expression);

pub(crate) const COMPLETION: &[Operation] = &[
    operation(
        "rotation.from_reflections",
        ST_ROTATION,
        &[
            Parameter::required("n1", Type::Vector, "The normal of the first mirror."),
            Parameter::required("n2", Type::Vector, "The normal of the second mirror."),
        ],
        Type::Rotation,
        "Composes two reflections in three dimensions, first n1, then n2.",
    ),
    operation(
        "rotation.to_reflections",
        CallStyle::Method,
        &[
            ROTATION,
            Parameter::keyword(
                "first",
                Type::Optional(&Type::AffineTransform),
                DefaultValue::Nothing,
                "An optional first reflection whose mirror contains the rotation axis.",
            ),
        ],
        Type::List(&Type::AffineTransform),
        "Returns the first and second mirrors. The canonical first normal is perpendicular to the axis and a coordinate direction.",
    ),
    operation(
        "rotation.angle",
        CallStyle::Property,
        &[ROTATION],
        Type::Expression,
        "The principal angle of a two- or three-dimensional rotation.",
    ),
    operation(
        "rotation.axis",
        CallStyle::Property,
        &[ROTATION],
        Type::Vector,
        "The unit axis of a nonidentity three-dimensional rotation.",
    ),
    operation(
        "rotation.to_quaternion",
        CallStyle::Method,
        &[ROTATION],
        EXPRS,
        "Returns the unit quaternion components in scalar-first order with nonnegative scalar part.",
    ),
    operation(
        "rotation.to_axis_angle",
        CallStyle::Method,
        &[ROTATION],
        EXPRS,
        "Returns the unit axis and the principal angle. The identity has no unique axis.",
    ),
    operation(
        "rotation.to_euler",
        CallStyle::Method,
        &[ROTATION, SEQUENCE, EULER_AXES],
        EXPRS,
        "Returns three Euler angles. At gimbal lock the last fixed-axis angle (first moving-axis angle) is zero.",
    ),
    operation(
        "rotation.slerp",
        CallStyle::Method,
        &[
            ROTATION,
            Parameter::required("other", Type::Rotation, "The destination rotation."),
            T,
        ],
        Type::Rotation,
        "Interpolates along the shortest spherical path between two rotations.",
    ),
    operation(
        "vector.slerp",
        CallStyle::Method,
        &[VECTOR, OTHER, T],
        Type::Vector,
        "Interpolates along the shortest spherical path between two real unit vectors.",
    ),
    operation(
        "rotation.translation",
        CallStyle::Property,
        &[ROTATION],
        Type::Vector,
        "The zero translation of a rotation.",
    ),
    operation(
        "rotation.to_homogeneous_matrix",
        CallStyle::Method,
        &[ROTATION],
        Type::Matrix,
        "Returns the homogeneous matrix of the rotation.",
    ),
    operation(
        "rigid_transform.linear",
        CallStyle::Property,
        &[RIGID],
        Type::Matrix,
        "The linear part of the rigid transform.",
    ),
    operation(
        "rigid_transform.to_homogeneous_matrix",
        CallStyle::Method,
        &[RIGID],
        Type::Matrix,
        "Returns the homogeneous matrix of the rigid transform.",
    ),
    operation(
        "affine_transform",
        CallStyle::Constructor {
            on: Type::AffineTransform,
        },
        &[
            Parameter::required_keyword(
                "linear",
                Type::Matrix,
                "An invertible real square matrix.",
            ),
            Parameter::required_keyword(
                "translation",
                Type::Vector,
                "The displacement after the linear part.",
            ),
        ],
        Type::AffineTransform,
        "Constructs an invertible affine map.",
    ),
    operation(
        "affine_transform.linear",
        CallStyle::Property,
        &[AFFINE],
        Type::Matrix,
        "The linear part of the affine transform.",
    ),
    operation(
        "affine_transform.translation",
        CallStyle::Property,
        &[AFFINE],
        Type::Vector,
        "The translation of the affine transform.",
    ),
    operation(
        "affine_transform.to_homogeneous_matrix",
        CallStyle::Method,
        &[AFFINE],
        Type::Matrix,
        "Returns the homogeneous matrix of the affine transform.",
    ),
    operation(
        "affine_transform.inverse",
        CallStyle::Method,
        &[AFFINE],
        Type::AffineTransform,
        "Reverses the affine transform.",
    ),
    operation(
        "affine_transform_apply",
        CallStyle::Callable,
        &[AFFINE, VALUE],
        Type::Expression,
        "Applies the map; a covector uses the inverse transpose.",
    ),
    operation(
        "reflection",
        CallStyle::NamedFunction {
            python: "Reflection",
        },
        &[Parameter::required(
            "normal",
            Type::Vector,
            "A nonzero real normal to the mirror through the origin.",
        )],
        Type::AffineTransform,
        "Reflects across the hyperplane perpendicular to the normal.",
    ),
    operation(
        "scaling",
        CallStyle::Constructor { on: Type::Scaling },
        &[
            Parameter::required(
                "factors",
                Type::ExpressionOrTuple,
                "A uniform scale factor or per-axis factors.",
            ),
            FRAME_KEYWORD,
            ABOUT,
        ],
        Type::AffineTransform,
        "Scales along the axes of the frame about a fixed point.",
    ),
    operation(
        "scaling.along",
        CallStyle::Static { on: Type::Scaling },
        &[
            Parameter::required("direction", Type::Vector, "A nonzero real direction."),
            Parameter::required(
                "k",
                Type::Expression,
                "The nonzero factor along the direction.",
            ),
            ABOUT,
        ],
        Type::AffineTransform,
        "Scales one direction, leaving orthogonal directions unchanged.",
    ),
    operation(
        "transform_apply_collection",
        CallStyle::Protocol {
            python: "Transform.__mul__",
        },
        &[
            AFFINE,
            Parameter::required(
                "values",
                Type::List(&Type::Expression),
                "Points, vectors and covectors, in iteration order.",
            ),
        ],
        Type::List(&Type::Expression),
        "Applies a transform to every element, retaining each element's geometric kind.",
    ),
    operation(
        "frame.tree",
        CallStyle::Static { on: Type::Frame },
        &[Parameter::variadic(
            "things",
            &Type::Expression,
            "Frames and expressions containing frames.",
        )],
        Type::Expression,
        "Collects an immutable tree of (frame, children) pairs rooted at Frame.world.",
    ),
];
