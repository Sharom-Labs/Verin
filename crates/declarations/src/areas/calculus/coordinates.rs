use crate::*;

const CHART: Parameter =
    Parameter::required("coordinates", Type::Coordinates, "A coordinate system.");
const FRAME: Parameter = Parameter::keyword(
    "frame",
    Type::Optional(&Type::Frame),
    DefaultValue::Nothing,
    "The frame; defaults to Frame.world.",
);
const RADIUS: Parameter =
    Parameter::required_keyword("radius", Type::Text, "The name of the radial coordinate.");
const POLAR: Parameter = Parameter::required_keyword(
    "polar",
    Type::Text,
    "The name of the polar angle measured from positive z.",
);
const AZIMUTH: Parameter = Parameter::required_keyword(
    "azimuth",
    Type::Text,
    "The name of the angle from positive x toward positive y.",
);
const ST: CallStyle = CallStyle::Static {
    on: Type::Coordinates,
};
const COMPONENTS: Type = Type::List(&Type::Expression);

const fn operation(
    name: &'static str,
    style: CallStyle,
    parameters: &'static [Parameter],
    result: Type,
    documentation: &'static str,
) -> Operation {
    const REASON: &str =
        "The result is obtained by construction from the chart or the field's components.";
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
        "vector.is_conservative",
        CallStyle::Method,
        &[Parameter::required(
            "vector",
            Type::Vector,
            "A vector field.",
        )],
        Type::Truth,
        "Decides conservativity when an exact potential or a nonconservative witness is found; otherwise returns Unknown.",
    ),
    operation(
        "vector.potential",
        CallStyle::Method,
        &[Parameter::required(
            "vector",
            Type::Vector,
            "A vector field.",
        )],
        Type::Expression,
        "Returns a potential verified on the field’s domain, with a fresh additive constant; raises if no potential is established.",
    ),
    operation(
        "coordinate_jacobian",
        CallStyle::Protocol {
            python: "Expression.jacobian",
        },
        &[
            Parameter::required(
                "matrix",
                Type::Expression,
                "A vector field or a row or column of scalar expressions.",
            ),
            Parameter::option(
                "variables",
                Type::Optional(&Type::ExpressionOrTuple),
                DefaultValue::Nothing,
                "A chart or ordered variables; omit for an inferable chart.",
            ),
        ],
        Type::Matrix,
        "Returns the Jacobian of the components with respect to the selected chart axes.",
    ),
    operation(
        "coordinates.cartesian",
        ST,
        &[
            Parameter::variadic("names", &Type::Text, "One name per Cartesian axis."),
            FRAME,
        ],
        Type::Coordinates,
        "Returns the Cartesian chart of the given axes.",
    ),
    operation(
        "coordinates.polar",
        ST,
        &[RADIUS, AZIMUTH, FRAME],
        Type::Coordinates,
        "Returns a planar polar chart, regular away from the origin and angular seam.",
    ),
    operation(
        "coordinates.cylindrical",
        ST,
        &[RADIUS, AZIMUTH, FRAME],
        Type::Coordinates,
        "Returns a cylindrical chart with axial coordinate z.",
    ),
    operation(
        "coordinates.spherical",
        ST,
        &[RADIUS, POLAR, AZIMUTH, FRAME],
        Type::Coordinates,
        "Returns a spherical chart, regular away from the origin, the poles and the angular seam.",
    ),
    operation(
        "coordinates_unpack",
        CallStyle::Protocol {
            python: "Coordinates.__iter__",
        },
        &[CHART],
        COMPONENTS,
        "Returns the ordered symbols owned by the coordinate system.",
    ),
    operation(
        "coordinate_vector",
        CallStyle::Protocol {
            python: "Vector.__new__",
        },
        &[
            CHART,
            Parameter::required(
                "components",
                COMPONENTS,
                "The components in the chart's orthonormal basis.",
            ),
        ],
        Type::Vector,
        "Constructs a vector field in a coordinate basis.",
    ),
    operation(
        "vector.in_coordinates",
        CallStyle::Method,
        &[
            Parameter::required(
                "vector",
                Type::Vector,
                "A vector field in a coordinate basis.",
            ),
            CHART,
        ],
        Type::Vector,
        "Changes both variable names and the orthonormal basis of a vector field.",
    ),
];
