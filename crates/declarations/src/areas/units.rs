use crate::*;

pub const OPERATIONS: &[Operation] = &[
    Operation {
        name: "nominal",
        area: Area::Units,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "name",
            Type::Text,
            "The full lowercase IAU name, such as `solar_mass_parameter` or `earth_polar_radius`.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Returns the exact convention recorded in IAU 2015 Resolution B3.",
        },
        certificate: Certification::None {
            reason: "The catalogue does not assert a physical measurement.",
        },
        documentation: "Return an exact nominal solar or planetary quantity in coherent SI units. A mass parameter is GM, not a mass.",
    },
    Operation {
        name: "unit",
        area: Area::Units,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "name",
            Type::Text,
            "The exact unit symbol, such as `km`, `μs`, or `kg`.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Looking a unit up by name builds a value; it states nothing mathematical.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify; each catalogue scale is checked against the SI Brochure by tests.",
        },
        documentation: "Returns the SI unit (or unit accepted for use with the SI) with this exact symbol, prefixes included.",
    },
    Operation {
        name: "quantity_kind",
        area: Area::Units,
        style: CallStyle::Function,
        parameters: &[Parameter::required(
            "name",
            Type::Text,
            "The exact kind name, such as `mass` or `electric_charge`.",
        )],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Looking a kind up by name builds a set; it states nothing mathematical.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns the set of quantities of the kind with this exact name, with the kind's default values: the domain of a `quantity=` symbol.",
    },
    Operation {
        name: "unit_catalogue",
        area: Area::Units,
        style: CallStyle::Function,
        parameters: &[],
        result: Type::List(&Type::List(&Type::Text)),
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "A listing of names states nothing mathematical.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Returns every unit symbol paired with the kind whose namespace lists it (empty for none), then every kind paired with an empty symbol.",
    },
    Operation {
        name: "convert_units",
        area: Area::Units,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required("expression", Type::Expression, "The quantity to convert."),
            Parameter::required(
                "target",
                Type::UnitTarget,
                "A unit, a product of units such as `m/s`, or a system module such as `units.si` or `units.imperial`.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::Kind {
            kind: "equivalence",
            statement: "The result is `c * target` for an exact coefficient `c` free of units, equal to `expression`.",
        },
        certificate: Certification::Kind {
            kind: "unit_conversion",
            checker: "unit_conversion",
        },
        documentation: "Converts exactly within the SI dimension system, accepting explicit units, system preferences, or an absolute offset scale; incompatible dimensions and kinds raise.",
    },
    Operation {
        name: "as_kind",
        area: Area::Units,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "expression",
                Type::Expression,
                "A quantity of the matching dimension.",
            ),
            Parameter::required(
                "kind",
                Type::QuantityKind,
                "The intended kind, such as `units.torque`.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Attaching a kind does not change the quantity's value.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "States the kind of a quantity of matching dimension whose kind is not already known, without changing its value.",
    },
    Operation {
        name: "temperature_at",
        area: Area::Units,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "scale",
                Type::OffsetScale,
                "The offset scale, such as `units.temperature.celsius`.",
            ),
            Parameter::required(
                "value",
                Type::Expression,
                "The numerical reading on that scale.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Constructing a reading states no mathematical claim.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Constructs an absolute temperature in kelvin.",
    },
    Operation {
        name: "temperature_difference",
        area: Area::Units,
        style: CallStyle::Method,
        parameters: &[
            Parameter::required(
                "scale",
                Type::OffsetScale,
                "The offset scale, such as `units.temperature.celsius`.",
            ),
            Parameter::required(
                "value",
                Type::Expression,
                "The numerical reading on that scale.",
            ),
        ],
        result: Type::Expression,
        lazy: LazyForm::No,
        cacheable: false,
        claim: Claim::None {
            reason: "Constructing a reading states no mathematical claim.",
        },
        certificate: Certification::None {
            reason: "There is no claim to certify.",
        },
        documentation: "Constructs a temperature difference in kelvin.",
    },
];
