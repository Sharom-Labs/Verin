//! Facts of kept calls, and the fact tests the construction rules share.
//! Facts are sufficient conditions that hold wherever the call is defined;
//! missing evidence means no claim.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FactBits, Facts, FunctionId, NodeView, StandardDomain,
};

pub(crate) const MARKERS: u32 = FactBits::HAS_HOLD
    | FactBits::HAS_PATTERN_VARIABLE
    | FactBits::HAS_PENDING
    | FactBits::HAS_INFINITY;
const FINITE: u16 = StandardDomain::NATURALS
    | StandardDomain::INTEGERS
    | StandardDomain::RATIONALS
    | StandardDomain::REALS
    | StandardDomain::COMPLEXES;
const REAL: u16 = StandardDomain::NATURALS
    | StandardDomain::INTEGERS
    | StandardDomain::RATIONALS
    | StandardDomain::REALS;

/// A finite complex scalar without markers: the arguments the rules
/// handle. Anything else (matrices, infinities, patterns, holds, pending
/// values) is kept as it is.
pub(crate) fn eligible(facts: &Facts) -> bool {
    facts.bits.contains(FactBits::SCALAR)
        && facts.domain.shape.is_none()
        && facts.domain.standard.0 & FINITE != 0
        && !facts.bits.contains(MARKERS)
}

pub(crate) fn real(facts: &Facts) -> bool {
    eligible(facts) && facts.domain.standard.0 & REAL != 0
}

pub(crate) fn integral(facts: &Facts) -> bool {
    eligible(facts)
        && facts.domain.standard.0 & (StandardDomain::NATURALS | StandardDomain::INTEGERS) != 0
}

pub(crate) fn nonzero(bits: FactBits) -> bool {
    bits.contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE)
}

/// An exact number, as a rational.
pub(crate) fn number(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

pub(crate) fn with_bits(domain: u16, bits: u32) -> Facts {
    let mut facts = Facts::default();
    facts.domain.standard = StandardDomain(domain | StandardDomain::COMPLEXES);
    facts.bits = FactBits(FactBits::SCALAR | bits);
    facts
}

const POSITIVE: u32 = FactBits::POSITIVE | FactBits::NONZERO | FactBits::NONNEGATIVE;
const NEGATIVE: u32 = FactBits::NEGATIVE | FactBits::NONZERO | FactBits::NONPOSITIVE;

pub(crate) fn compute(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Facts {
    infer(ctx, function, arguments).unwrap_or_default()
}

fn infer(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Result<Facts, Error> {
    let [argument] = arguments else {
        return Ok(Facts::default());
    };
    let source = ctx.facts(*argument)?;
    let markers = source.bits.0 & MARKERS;
    let mut source_unmarked = source.into_owned();
    source_unmarked.bits.0 &= !MARKERS;
    if !eligible(&source_unmarked) {
        return Ok(Facts {
            bits: FactBits(markers),
            ..Facts::default()
        });
    }
    let is_real = real(&source_unmarked);
    let is = |builtin: BuiltinFunction| function == builtin.id();
    let mut facts = if is(BuiltinFunction::Exp) {
        // Cedar.Rules.expNonzero, Cedar.Rules.expPositive.
        if is_real {
            with_bits(StandardDomain::REALS, POSITIVE)
        } else {
            with_bits(0, FactBits::NONZERO)
        }
    } else if is(BuiltinFunction::Log) {
        logarithm(ctx, *argument, &source_unmarked)?
    } else if is_real {
        // Cedar.Rules.sinReal, Cedar.Rules.cosReal, Cedar.Rules.tanReal.
        with_bits(StandardDomain::REALS, 0)
    } else {
        with_bits(0, 0)
    };
    facts.bits.0 |= markers;
    Ok(facts)
}

/// `log x` is real for positive real `x` (Cedar.Rules.logReal); for an
/// exact rational its sign follows `x` against one (Cedar.Rules.logPositive,
/// Cedar.Rules.logNegative).
fn logarithm(ctx: &Ctx<'_>, argument: Expr, source: &Facts) -> Result<Facts, Error> {
    if !(real(source) && source.bits.contains(FactBits::POSITIVE)) {
        return Ok(with_bits(0, 0));
    }
    let sign = match number(ctx, argument)? {
        Some(value) => match value.cmp(&Rational::from_integer(Integer::ONE)) {
            std::cmp::Ordering::Greater => POSITIVE,
            std::cmp::Ordering::Less => NEGATIVE,
            // log(1) is constructed as 0; never kept.
            std::cmp::Ordering::Equal => 0,
        },
        None => 0,
    };
    Ok(with_bits(StandardDomain::REALS, sign))
}
