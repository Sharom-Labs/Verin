//! The infinite values `infinity`, `-infinity`, and `complex_infinity`:
//! recognizing them, their facts, and the arithmetic rules on them. See
//! docs/design/numbers.md ("Infinities").
//!
//! `±∞` are the extended reals' `⊤` and `⊥` (Lean's `EReal`);
//! `complex_infinity` is the one point at infinity of the Riemann sphere.
//! They are atoms (nullary built-ins), never numbers: the finite-scalar
//! rules see them as ineligible (their facts carry `HAS_INFINITY`), so the
//! rules here run only on that cold path, and work without infinities pays
//! nothing. Where a value is not determined the result raises `Undefined`
//! (`∞ - ∞`, `0·∞`) or stays as built (`x·∞` for an `x` of unknown sign):
//! never a finite value that might be wrong.

mod power;
mod product;
mod sum;

pub use power::power;
pub use product::product;
pub use sum::sum;

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, FunctionId, NodeView,
    StandardDomain,
};

/// One of the three infinite values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Infinite {
    /// `+∞`, `EReal`'s `⊤`.
    Positive,
    /// `-∞`, `EReal`'s `⊥`.
    Negative,
    /// The unsigned point at infinity.
    Complex,
}

impl Infinite {
    pub fn builtin(self) -> BuiltinFunction {
        match self {
            Infinite::Positive => BuiltinFunction::Infinity,
            Infinite::Negative => BuiltinFunction::NegativeInfinity,
            Infinite::Complex => BuiltinFunction::ComplexInfinity,
        }
    }

    /// The infinite value with the opposite sign (`complex_infinity` is
    /// its own negation).
    pub fn negate(self) -> Infinite {
        match self {
            Infinite::Positive => Infinite::Negative,
            Infinite::Negative => Infinite::Positive,
            Infinite::Complex => Infinite::Complex,
        }
    }

    /// Which infinite value a function is, if any.
    #[inline]
    pub fn of_function(function: FunctionId) -> Option<Infinite> {
        if function == BuiltinFunction::Infinity.id() {
            Some(Infinite::Positive)
        } else if function == BuiltinFunction::NegativeInfinity.id() {
            Some(Infinite::Negative)
        } else if function == BuiltinFunction::ComplexInfinity.id() {
            Some(Infinite::Complex)
        } else {
            None
        }
    }
}

/// Which infinite value `e` is, if any (one node read).
#[inline]
pub fn infinite(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Infinite>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments: [],
        } => Infinite::of_function(function),
        _ => None,
    })
}

/// The node of an infinite value.
pub fn value(ctx: &Ctx<'_>, infinite: Infinite) -> Result<Expr, Error> {
    ctx.construct_builtin(infinite.builtin(), &[])
}

/// Whether `e` contains an infinite value (one facts read).
#[inline]
pub fn contains_infinity(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx.facts(e)?.bits.contains(FactBits::HAS_INFINITY))
}

/// `Undefined` for an operation on infinite values that has no value.
pub fn undefined(what: &str) -> Error {
    Error::new(ErrorKind::Undefined { condition: None }, what)
}

/// The facts rule of the three atoms: `±∞` are signed members of the
/// extended reals (not of the reals); `complex_infinity` is a nonzero
/// member of the extended complex numbers (not of the complex numbers).
pub(crate) fn facts(_ctx: &Ctx<'_>, function: FunctionId, _arguments: &[Expr]) -> Facts {
    let mut facts = Facts::default();
    let common = FactBits::SCALAR | FactBits::NONZERO | FactBits::HAS_INFINITY;
    let (standard, sign) = match Infinite::of_function(function) {
        Some(Infinite::Positive) => (
            StandardDomain::EXTENDED_REALS,
            FactBits::POSITIVE | FactBits::NONNEGATIVE,
        ),
        Some(Infinite::Negative) => (
            StandardDomain::EXTENDED_REALS,
            FactBits::NEGATIVE | FactBits::NONPOSITIVE,
        ),
        Some(Infinite::Complex) | None => (StandardDomain::EXTENDED_COMPLEXES, 0),
    };
    facts.domain.standard = StandardDomain(standard);
    facts.bits = FactBits(common | sign);
    facts
}

/// The sign of a finite real factor or term, from its facts: `Some(true)`
/// for positive, `Some(false)` for negative, `None` when unknown or when
/// the value is not a finite real scalar.
pub(crate) fn finite_real_sign(facts: &Facts) -> Option<bool> {
    if !crate::facts::eligible(facts) || !crate::facts::real(facts) {
        return None;
    }
    if facts.bits.contains(FactBits::POSITIVE) {
        Some(true)
    } else if facts.bits.contains(FactBits::NEGATIVE) {
        Some(false)
    } else {
        None
    }
}
