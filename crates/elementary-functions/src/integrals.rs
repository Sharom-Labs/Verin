//! Registration of the exponential, logarithmic and trigonometric integrals.
use verin_kernel::{
    ConstructRule, Construction, Error, FactBits, Implementation, Integer, PropertyValue,
    RegistrationError, RegistryBuilder, RuleOutcome,
};

use crate::{descriptor, enclosure, facts};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let box_key = builder.property_key(crate::ENCLOSURE);
    let point = builder.property_key(crate::POINT_ENCLOSURE);
    let total = builder.property_key(crate::TOTAL);
    let entries: &[(&str, Implementation, Option<ConstructRule>)] = &[
        (
            "exponential_integral",
            enclosure::exponential_integral,
            None,
        ),
        (
            "logarithmic_integral",
            enclosure::logarithmic_integral,
            Some(|c| zero(c, "Verin.Rules.logarithmicIntegralZero")),
        ),
        (
            "sine_integral",
            enclosure::sine_integral,
            Some(|c| zero(c, "Verin.Rules.sineIntegralZero")),
        ),
        ("cosine_integral", enclosure::cosine_integral, None),
        (
            "hyperbolic_sine_integral",
            enclosure::hyperbolic_sine_integral,
            Some(|c| zero(c, "Verin.Rules.hyperbolicSineIntegralZero")),
        ),
        (
            "hyperbolic_cosine_integral",
            enclosure::hyperbolic_cosine_integral,
            None,
        ),
        (
            "fresnel_sine",
            enclosure::fresnel_sine,
            Some(|c| zero(c, "Verin.Rules.fresnelSineZero")),
        ),
        (
            "fresnel_cosine",
            enclosure::fresnel_cosine,
            Some(|c| zero(c, "Verin.Rules.fresnelCosineZero")),
        ),
    ];
    for &(name, implementation, at_zero) in entries {
        let id = builder.function(descriptor(name, 1, at_zero, None))?;
        for key in [box_key, point] {
            builder.function_property(id, key, PropertyValue::Native(implementation))?;
        }
        if at_zero.is_some() && name != "logarithmic_integral" {
            // These are normalized entire primitives.
            builder.function_property(id, total, PropertyValue::Flag(true))?;
        }
    }
    let id = builder.function(descriptor(
        "generalized_exponential_integral",
        2,
        None,
        None,
    ))?;
    builder.function_property(
        id,
        box_key,
        PropertyValue::Native(enclosure::generalized_exponential_integral),
    )?;
    for (name, implementation) in [
        ("gamma_lower", enclosure::gamma_lower as Implementation),
        ("gamma_upper", enclosure::gamma_upper),
    ] {
        let id = builder.function(descriptor(name, 2, None, None))?;
        builder.function_property(id, box_key, PropertyValue::Native(implementation))?;
    }
    Ok(())
}

fn zero(c: &mut Construction<'_, '_>, theorem: &'static str) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let f = ctx.facts(c.arguments()[0])?;
    if !facts::eligible(&f) || !f.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let value = ctx.integer(Integer::ZERO)?;
    c.cite(theorem);
    Ok(RuleOutcome::Replace(value))
}
