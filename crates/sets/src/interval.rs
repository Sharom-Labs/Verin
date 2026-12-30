//! Real intervals: `Interval(start, end, left_open, right_open)`, the
//! flags being the constants `true` or `false`. Like Lean's `Set.Icc`,
//! `Set.Ioo`, and the rest, an interval with `start > end` is empty, not an
//! error.

use verin_kernel::{
    BuiltinFunction, Construction, Ctx, Decorations, DomainFact, Error, ErrorKind, Expr, FactBits,
    Facts, FunctionDescriptor, FunctionProperties, NodeView, PropertyValue, RegistrationError,
    RegistryBuilder, RuleOutcome, StandardDomain,
};

use crate::standard::REAL;

pub(crate) const NAME: &str = "Interval";

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let id = builder.function(FunctionDescriptor {
        name: NAME.into(),
        decorations: Decorations::default(),
        arity: Some(4),
        properties: FunctionProperties::default(),
        construct: Some(construct),
        facts: None,
    })?;
    let container = builder.property_key(verin_core_functions::DEFINED_WITH_ARGUMENTS);
    builder.function_property(id, container, PropertyValue::Flag(true))
}

/// Checks that both end flags are `true` or `false`.
fn construct(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    for (&flag, parameter) in construction.arguments()[2..]
        .iter()
        .zip(["left_open", "right_open"])
    {
        if flag_value(ctx, flag)?.is_none() {
            return Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: parameter.into(),
                },
                format!("an Interval's `{parameter}` must be true or false"),
            ));
        }
    }
    Ok(RuleOutcome::Keep)
}

fn flag_value(ctx: &Ctx<'_>, flag: Expr) -> Result<Option<bool>, Error> {
    Ok(match ctx.view(flag)? {
        NodeView::Call { function, .. } if function == BuiltinFunction::True.id() => Some(true),
        NodeView::Call { function, .. } if function == BuiltinFunction::False.id() => Some(false),
        _ => None,
    })
}

/// Whether `e` is `infinity` or `-infinity`.
fn signed_infinity(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(
        matches!(ctx.view(e)?, NodeView::Call { function, arguments: [] }
        if function == BuiltinFunction::Infinity.id()
            || function == BuiltinFunction::NegativeInfinity.id()),
    )
}

/// Facts of every member of `Interval(start, end, left_open, right_open)`.
///
/// Members lie between the endpoints, so with both endpoints real they are
/// real; a member is at least `start`, so a nonnegative start makes it
/// nonnegative, and positive if the start is positive or excluded. The same
/// holds downward from `end`. An endpoint `±∞` is open (members are real)
/// or closed (members are extended reals). Nothing more is claimed: an
/// endpoint that is not proved real gives only that members are scalars,
/// finite ones when both bounds are finite (or an excluded infinity).
pub(crate) fn member_facts(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Facts, Error> {
    let mut facts = Facts {
        domain: DomainFact::default(),
        bits: FactBits(FactBits::SCALAR),
        slots: Vec::new(),
    };
    let [start, end, left_open, right_open] = arguments else {
        return Ok(facts);
    };
    let left_open = flag_value(ctx, *left_open)? == Some(true);
    let right_open = flag_value(ctx, *right_open)? == Some(true);
    // An endpoint `±∞` bounds nothing: open there, every member is real;
    // closed, the infinity itself is a member (an extended real).
    let (start_infinite, end_infinite) =
        (signed_infinity(ctx, *start)?, signed_infinity(ctx, *end)?);
    let start = ctx.facts(*start)?;
    let end = ctx.facts(*end)?;
    let real = |facts: &Facts| facts.domain.standard.contains(StandardDomain::REALS);
    if !(real(&start) || start_infinite) || !(real(&end) || end_infinite) {
        // Not proved real, but a member between finite bounds is finite
        // (`a ≤ z ≤ b < ∞`), as is one below an excluded `∞`.
        let bounded = |facts: &Facts, infinite: bool, open: bool| {
            facts.is_finite_scalar() || (infinite && open)
        };
        if bounded(&start, start_infinite, left_open) && bounded(&end, end_infinite, right_open) {
            facts.domain.standard =
                StandardDomain(StandardDomain::COMPLEXES | StandardDomain::EXTENDED_COMPLEXES);
        }
        return Ok(facts);
    }
    let closed_at_infinity = (start_infinite && !left_open) || (end_infinite && !right_open);
    facts.domain.standard = StandardDomain(if closed_at_infinity {
        StandardDomain::EXTENDED_REALS
    } else {
        REAL
    });
    let has = |facts: &Facts, flags: u32| facts.bits.0 & flags != 0;
    let nonnegative = FactBits::NONNEGATIVE | FactBits::POSITIVE | FactBits::ZERO;
    let nonpositive = FactBits::NONPOSITIVE | FactBits::NEGATIVE | FactBits::ZERO;
    if has(&start, nonnegative) {
        facts.bits.0 |= FactBits::NONNEGATIVE;
        if left_open || has(&start, FactBits::POSITIVE) {
            facts.bits.0 |= FactBits::POSITIVE | FactBits::NONZERO;
        }
    }
    if has(&end, nonpositive) {
        facts.bits.0 |= FactBits::NONPOSITIVE;
        if right_open || has(&end, FactBits::NEGATIVE) {
            facts.bits.0 |= FactBits::NEGATIVE | FactBits::NONZERO;
        }
    }
    Ok(facts)
}
