use crate::{Ctx, Error, Expr, NodeView};

/// The standard number sets, as a compact fact. Each flag means "provably a
/// member"; several can hold at once (an integer is also rational).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StandardDomain(pub u16);

impl StandardDomain {
    pub const NATURALS: u16 = 1 << 0;
    pub const INTEGERS: u16 = 1 << 1;
    pub const RATIONALS: u16 = 1 << 2;
    pub const REALS: u16 = 1 << 3;
    /// Finite complex numbers: every Symbol by default.
    pub const COMPLEXES: u16 = 1 << 4;
    /// Reals plus the two infinities (Lean's `EReal`).
    pub const EXTENDED_REALS: u16 = 1 << 5;
    /// Complex numbers plus complex infinity.
    pub const EXTENDED_COMPLEXES: u16 = 1 << 6;
    /// The finite number sets, ℕ ⊆ ℤ ⊆ ℚ ⊆ ℝ ⊆ ℂ: membership in any one
    /// proves a value finite. The extended sets do not.
    pub const FINITE: u16 =
        Self::NATURALS | Self::INTEGERS | Self::RATIONALS | Self::REALS | Self::COMPLEXES;

    pub fn contains(self, flag: u16) -> bool {
        self.0 & flag != 0
    }
}

/// Simple facts computed once per node at construction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FactBits(pub u32);

impl FactBits {
    pub const POSITIVE: u32 = 1 << 0;
    pub const NEGATIVE: u32 = 1 << 1;
    pub const ZERO: u32 = 1 << 2;
    pub const NONZERO: u32 = 1 << 3;
    pub const NONNEGATIVE: u32 = 1 << 4;
    pub const NONPOSITIVE: u32 = 1 << 5;
    /// Commutes under multiplication (numbers and scalar symbols do,
    /// matrices do not).
    pub const SCALAR: u32 = 1 << 6;
    /// Contains a pattern variable (operations on it are deferred).
    pub const HAS_PATTERN_VARIABLE: u32 = 1 << 7;
    /// Contains a pending (deferred) value.
    pub const HAS_PENDING: u32 = 1 << 8;
    /// Contains a `Hold`.
    pub const HAS_HOLD: u32 = 1 << 9;
    /// Contains a node with a registered fact slot value (a unit, for
    /// example). Registered slot hooks run only on nodes that have it or
    /// that a facts rule gave a slot value, and on symbols, so work that
    /// never uses a plug-in's slot never pays for its hook.
    pub const HAS_SLOT_VALUE: u32 = 1 << 10;
    /// Contains an infinite value (`infinity`, `-infinity`,
    /// `complex_infinity`). Finite-scalar rules (collecting terms,
    /// distributing, polynomial arithmetic) test it to stay off values
    /// where their laws fail (`∞ - ∞`, `0·∞`). Set by the infinities'
    /// facts rule; the kernel propagates it to every ancestor.
    pub const HAS_INFINITY: u32 = 1 << 11;
    /// Contains a part that may be undefined somewhere, such as `1/x` or
    /// `log(x)`; without it, the value is defined wherever its symbols are.
    /// The kernel sets it by the function's
    /// [`Definedness`](crate::Definedness) and propagates it to every
    /// ancestor, so dropping a value without it needs no look inside.
    pub const HAS_PARTIAL: u32 = 1 << 13;
    /// This call is a presentation view of its first argument. It can
    /// carry printing data in later arguments, but ordinary construction
    /// and forcing consume the underlying value, not the presentation.
    /// A registered function may set this on its own facts; it does not
    /// propagate to ancestors.
    pub const PRESENTATION: u32 = 1 << 12;

    pub fn contains(self, flag: u32) -> bool {
        self.0 & flag != 0
    }
}

/// The shape of a matrix-valued expression; dimensions may be symbolic.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Shape(pub Vec<Expr>);

/// What is known about the set a value belongs to.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct DomainFact {
    /// Membership in standard number sets (for entries, if a matrix).
    pub standard: StandardDomain,
    /// `Some` for matrix- and vector-valued expressions.
    pub shape: Option<Shape>,
    /// A non-standard declared domain, such as `Interval(0, 1)`, as a set
    /// expression. The kernel stores it; the sets crate interprets it.
    pub custom: Option<Expr>,
}

/// Identifies a registered fact slot (dimension, ring, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FactSlotId(pub(crate) u16);

/// A slot value. Its meaning belongs to the crate that registered the slot
/// (for example an index into the units crate's dimension table).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FactValue(pub u64);

/// Computes a slot's value for a newly constructed node, or rejects the node
/// (for example, adding a length to a time raises at construction).
///
/// Called for symbols (whose declared domain may carry a slot value), and
/// for any other node only when a child carries a slot value or the
/// function's facts rule gave one: numbers, and nodes built only from
/// nodes without slot values, never get one.
pub type FactSlotHook = fn(&Ctx<'_>, NodeView<'_>) -> Result<Option<FactValue>, Error>;

/// Interprets a declared symbol domain: the facts every member of `set`
/// provably has (standard-domain membership, sign, scalar), or an error if
/// `set` is not a set. Registered once, by the crate that owns sets; the
/// kernel calls it when a symbol is defined with a domain and never looks
/// inside sets itself.
pub type DomainFactsHook = fn(&Ctx<'_>, Expr) -> Result<Facts, Error>;

/// Computes the facts of an application of a non-named head to arguments
/// (`f(t)` for a declared undefined function `f`, `f′(t)`): what every value
/// of the head at those arguments provably is, or an error if the head
/// cannot take them (a declared arity is not met). Registered once, by the
/// crate that owns sets, which reads the head's declared domain; the kernel
/// calls it when an application node is first built and never looks inside
/// the head itself. Without it, applications have no facts.
pub type ApplicationFactsHook = fn(&Ctx<'_>, Expr, &[Expr]) -> Result<Facts, Error>;

#[derive(Clone, Debug)]
pub struct FactSlotDescriptor {
    /// Exact name, used by other crates to find the slot at runtime.
    pub name: String,
    pub hook: FactSlotHook,
}

/// All build-time facts of a node.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Facts {
    pub domain: DomainFact,
    pub bits: FactBits,
    /// Values of registered slots, sorted by slot.
    pub slots: Vec<(FactSlotId, FactValue)>,
}

impl Facts {
    /// Whether the value is provably a finite complex number: a scalar with
    /// no shape, in one of the finite number sets
    /// ([`StandardDomain::FINITE`]), with no infinity inside. This is the
    /// test for the laws of a field (`a - a = 0`, `a/a = 1` for `a ≠ 0`,
    /// distribution): a value without it may be infinite (a symbol in
    /// `ExtendedReals`, a function with an extended codomain), or not a
    /// number at all. Not having [`FactBits::HAS_INFINITY`] alone proves
    /// nothing: only explicit infinities set it.
    #[inline]
    pub fn is_finite_scalar(&self) -> bool {
        self.bits.0 & (FactBits::SCALAR | FactBits::HAS_INFINITY) == FactBits::SCALAR
            && self.domain.standard.0 & StandardDomain::FINITE != 0
            && self.domain.shape.is_none()
    }
}
