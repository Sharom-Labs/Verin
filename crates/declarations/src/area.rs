/// The crate that implements an operation and registers it at startup.
///
/// Only crates that may own public operations appear: the areas, the
/// libraries and services above the kernel, and the plug-ins. Construction
/// (`add`, `multiply`, `power`) is not here: the kernel owns it.
///
/// Generated files are split by area, so adding an operation rewrites only
/// its own area's files.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Area {
    // Libraries and services.
    Rewriting,
    Printing,
    Parsing,
    Storage,
    Lean,
    Checking,
    // Plug-ins.
    Units,
    // Areas.
    Sets,
    Numeric,
    NumberTheory,

    Algebra,
    AlgebraicNumbers,
    ElementaryFunctions,
    SpecialFunctions,
    Conditions,
    LinearAlgebra,
    Calculus,
    Simplification,
    Solving,
    Integration,
}

impl Area {
    /// Every area, in a fixed order (the order generated lists use).
    pub const ALL: &'static [Area] = &[
        Area::Rewriting,
        Area::Printing,
        Area::Parsing,
        Area::Storage,
        Area::Lean,
        Area::Checking,
        Area::Units,
        Area::Sets,
        Area::Numeric,
        Area::NumberTheory,
        Area::Algebra,
        Area::AlgebraicNumbers,
        Area::ElementaryFunctions,
        Area::SpecialFunctions,
        Area::Conditions,
        Area::LinearAlgebra,
        Area::Calculus,
        Area::Simplification,
        Area::Solving,
        Area::Integration,
    ];

    /// The crate name without the `verin-` prefix, as in the workspace:
    /// `elementary-functions`.
    pub fn crate_suffix(self) -> &'static str {
        match self {
            Area::Rewriting => "rewriting",
            Area::Printing => "printing",
            Area::Parsing => "parsing",
            Area::Storage => "storage",
            Area::Lean => "lean",
            Area::Checking => "checking",
            Area::Units => "units",
            Area::Sets => "sets",
            Area::Numeric => "numeric",
            Area::NumberTheory => "number-theory",

            Area::Algebra => "algebra",
            Area::AlgebraicNumbers => "algebraic-numbers",
            Area::ElementaryFunctions | Area::SpecialFunctions => "elementary-functions",
            Area::Conditions => "conditions",
            Area::LinearAlgebra => "linear-algebra",
            Area::Calculus => "calculus",
            Area::Simplification => "simplification",
            Area::Solving => "solving",
            Area::Integration => "integration",
        }
    }

    /// The full crate name: `verin-elementary-functions`.
    pub fn crate_name(self) -> String {
        format!("verin-{}", self.crate_suffix())
    }

    /// The area as a snake-case identifier, used for generated file and
    /// module names: `elementary_functions`.
    pub fn module_name(self) -> String {
        if self == Area::SpecialFunctions {
            "special_functions".into()
        } else {
            self.crate_suffix().replace('-', "_")
        }
    }
}
