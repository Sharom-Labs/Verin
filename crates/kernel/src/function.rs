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
    /// 32 bits, so that [`FunctionProperties`] stays small.
    Integer(i32),
    /// A nullary built-in, such as `True` for `And`.
    Constant(BuiltinFunction),
}

/// How the calls of a function bind symbols: which arguments name them, and
/// which arguments they are bound in. Substitution, function application,
/// and free symbols read it, so that a bound symbol is neither replaced nor
/// confused with one of the same name outside.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolBinding {
    /// `for_all(x, …, body)`: the symbols before the last argument.
    BeforeBody,
    /// `ImageSet(element, n, …)`, with an optional final condition: the
    /// symbols after the first argument, bound in it and the condition.
    AfterElement,
    /// `limit(e, x, to, …)`: the second argument, bound in the first only.
    /// A call with fewer or more arguments than this binds nothing.
    Second { fewest: u8, most: u8 },
    /// `integral(f, x)`: the second of exactly two arguments, bound in the
    /// first. The value is a function of the same `x`, so the call depends
    /// on `x` even though nothing can be put in for it.
    Antiderivative,
    /// `solve(equations, (x, y), …)`: the symbols in the tuple that is the
    /// second argument, bound in all the others.
    SecondTuple,
}

/// Where a call is defined, given that its arguments are: whether it gets
/// [`FactBits::HAS_PARTIAL`](crate::FactBits::HAS_PARTIAL).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Definedness {
    /// Nothing is known (`log`, `gamma`): the call may be undefined.
    #[default]
    Unknown,
    /// Everywhere, for finite arguments (`sin`). Set by the property
    /// [`TOTAL`](crate::TOTAL).
    Total,
    /// Everywhere (a tuple, a set). Rows of a static catalogue set it with
    /// the property [`DEFINED_WITH_ARGUMENTS`](crate::DEFINED_WITH_ARGUMENTS).
    WithArguments,
    /// The function's facts rule sets the bit itself, as for powers.
    ByFacts,
}

/// The per-function property (`PropertyValue::Flag(true)`) of a total
/// function: a call is a finite complex value wherever its arguments are
/// defined, as `f : ℂ → ℂ` in Lean (`exp`, `sin`, `pi`; not `log` or
/// `tan`). The crate that owns the function sets it; the erasure check
/// `D(t)` reads it, so dropping `exp(x)` from `0·exp(x)` or `exp(x)⁰`
/// needs nothing beyond `x`'s own definedness.
pub const TOTAL: &str = "total";

/// The property of a container (a tuple, a set, a vector) in a static
/// catalogue: defined, though not a number, wherever its arguments are.
/// Registered functions set [`Definedness::WithArguments`] themselves.
pub const DEFINED_WITH_ARGUMENTS: &str = "defined_with_arguments";

impl Definedness {
    /// What a flag under the property `name` says.
    pub(crate) fn of_property(name: &str) -> Option<Definedness> {
        match name {
            TOTAL => Some(Definedness::Total),
            DEFINED_WITH_ARGUMENTS => Some(Definedness::WithArguments),
            _ => None,
        }
    }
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
    /// The symbols a call binds. `for_all` and `exists` always bind theirs.
    /// A guard on an argument stays there where it mentions a bound symbol,
    /// even if the function does not keep its argument guards.
    pub binds_symbols: Option<SymbolBinding>,
    /// The rule itself keeps, as conditions, the definedness of everything
    /// it drops (`x/x` is `1` where `x ≠ 0`). Otherwise the kernel compares
    /// each changed outcome with the arguments through the registered
    /// [`KeepDefinedness`](crate::KeepDefinedness) hook. Only for rules that
    /// run too often for that comparison.
    pub keeps_definedness: bool,
    /// Where a call is defined.
    pub definedness: Definedness,
}

// Every registry holds these for hundreds of functions, next to 128-bit
// hashes: one word more costs each of them sixteen bytes.
const _: () = assert!(size_of::<FunctionProperties>() <= 24);

impl FunctionProperties {
    /// Whether a changed outcome is compared with the arguments: where
    /// an argument is undefined, a strict call is, and must stay so.
    pub(crate) fn checks_definedness(&self) -> bool {
        !self.keeps_definedness && self.strict()
    }

    /// Whether a call is undefined wherever an argument is: not when the
    /// function holds its arguments, keeps their guards, or binds symbols
    /// in them.
    pub fn strict(&self) -> bool {
        !self.holds_arguments && !self.keeps_argument_guards && self.binds_symbols.is_none()
    }
}

impl Default for FunctionProperties {
    fn default() -> FunctionProperties {
        FunctionProperties {
            associative: false,
            commutativity: Commutativity::Never,
            identity: None,
            holds_arguments: false,
            keeps_argument_guards: false,
            binds_symbols: None,
            keeps_definedness: false,
            definedness: Definedness::Unknown,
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
