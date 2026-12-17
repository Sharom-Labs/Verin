use crate::{Construction, Ctx, Decorations, Error, Expr, Facts, RuleOutcome};

/// Identifies a function. Built-in functions have fixed identifiers (see
/// [`BuiltinFunction`]) for a jump-table fast path; others are assigned at
/// registration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FunctionId(pub(crate) u32);

/// Functions with fixed identifiers. Append-only: identifiers never change.
///
/// The kernel only knows their names and numbers. Their rules and meaning are
/// registered by the crates that own them (`core-functions`,
/// `elementary-functions`, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u32)]
pub enum BuiltinFunction {
    Add = 0,
    Multiply = 1,
    Power = 2,
    Equal = 3,
    NotEqual = 4,
    Less = 5,
    LessOrEqual = 6,
    Greater = 7,
    GreaterOrEqual = 8,
    Element = 9,
    And = 10,
    Or = 11,
    Not = 12,
    Implies = 13,
    ForAll = 14,
    Exists = 15,
    Hold = 16,
    Tuple = 17,
    True = 18,
    False = 19,
    /// Ordered branches `value, condition, ...`; a final condition `True`
    /// is the otherwise branch. Registered by `core-functions`.
    Piecewise = 20,
    /// `+∞` (Lean's `EReal` `⊤`). Not a `Number`: an infinite value.
    /// Registered by `core-functions`, like the next two; fixed identifiers
    /// let the arithmetic rules recognize them on their cold path with one
    /// comparison and no registry lookup.
    Infinity = 21,
    /// `-∞` (`EReal` `⊥`): one atom, not the product `-1·∞`.
    NegativeInfinity = 22,
    /// The single unsigned point at infinity of the Riemann sphere.
    ComplexInfinity = 23,
    Exp = 32,
    Log = 33,
    Sin = 34,
    Cos = 35,
    Tan = 36,
    Sqrt = 37,
    Magnitude = 38,
}

impl BuiltinFunction {
    pub fn id(self) -> FunctionId {
        FunctionId(self as u32)
    }
}

/// How the generic canonical form treats argument order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Commutativity {
    /// Order matters (the default).
    Never,
    /// Arguments are sorted canonically.
    Always,
    /// Only arguments whose facts say they commute (scalars) are sorted;
    /// others, such as matrices, keep their relative order.
    AmongScalars,
}

/// An identity element, described without a workspace so the registry can
/// hold it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Identity {
    Integer(i64),
    /// A nullary built-in, such as `True` for `And`.
    Constant(BuiltinFunction),
}

/// Properties the kernel's generic construction applies before any rule.
#[derive(Clone, Copy, Debug)]
pub struct FunctionProperties {
    pub associative: bool,
    pub commutativity: Commutativity,
    /// Arguments equal to this are removed; with none left, the result is
    /// this value.
    pub identity: Option<Identity>,
    /// Holds its arguments as given (no generic canonical form), as `Tuple`
    /// and `Hold` do.
    pub holds_arguments: bool,
    /// Guards on arguments stay on them instead of floating up to the
    /// result: the rule sees each guarded argument as given. Piecewise
    /// values use it, so a branch's guards stay on that branch. Arguments
    /// are then taken as given (no flattening or identity removal), so the
    /// function should be neither associative nor have an identity.
    pub keeps_argument_guards: bool,
}

impl Default for FunctionProperties {
    fn default() -> FunctionProperties {
        FunctionProperties {
            associative: false,
            commutativity: Commutativity::Never,
            identity: None,
            holds_arguments: false,
            keeps_argument_guards: false,
        }
    }
}

/// Construction rule: may keep the node, replace it, or raise. It receives
/// arguments already in generic canonical form, with guards stripped
/// (unless the function [keeps them](FunctionProperties::keeps_argument_guards)).
pub type ConstructRule = fn(&mut Construction<'_, '_>) -> Result<RuleOutcome, Error>;

/// Computes build-time facts of a kept node from its arguments' facts.
pub type FactsRule = fn(&Ctx<'_>, FunctionId, &[Expr]) -> Facts;

/// Everything the kernel needs to know about one function.
#[derive(Clone, Debug)]
pub struct FunctionDescriptor {
    /// Exact name, as printed and parsed.
    pub name: String,
    pub decorations: Decorations,
    /// `None` means any number of arguments.
    pub arity: Option<u32>,
    pub properties: FunctionProperties,
    pub construct: Option<ConstructRule>,
    pub facts: Option<FactsRule>,
}
