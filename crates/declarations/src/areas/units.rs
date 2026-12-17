use crate::*;

pub const OPERATIONS: &[Operation] = &[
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
                Type::Expression,
                "A unit or a product of units of the same dimension and kind, such as `m/s`.",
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
        documentation: "Returns the quantity as an exact coefficient times `target`, within SI; converting across kinds that share a dimension (Hz and Bq, Hz and rad/s) raises.",
    },
];
