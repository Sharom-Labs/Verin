//! The entire error-function family. Calls stay in their own form so
//! complementary evaluation need not subtract rounded values in Python.
use verin_kernel::{
    Construction, Error, FactBits, Integer, PropertyValue, RegistrationError, RegistryBuilder,
    RuleOutcome, StandardDomain,
};

use crate::{descriptor, enclosure, facts};

fn zero_rule(c: &mut Construction<'_, '_>, complement: bool) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let f = ctx.facts(c.arguments()[0])?;
    if !facts::eligible(&f) || !f.bits.contains(FactBits::ZERO) {
        return Ok(RuleOutcome::Keep);
    }
    let value = ctx.integer(if complement {
        Integer::ONE
    } else {
        Integer::ZERO
    })?;
    Ok(RuleOutcome::Replace(value))
}

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let box_key = builder.property_key(crate::ENCLOSURE);
    let point = builder.property_key(crate::POINT_ENCLOSURE);
    let total = builder.property_key(crate::TOTAL);
    let entries: [(
        &str,
        verin_kernel::ConstructRule,
        verin_kernel::Implementation,
    ); 3] = [
        (
            "error_function",
            |c| {
                let result = zero_rule(c, false)?;
                if matches!(result, RuleOutcome::Replace(_)) {
                    c.cite("Verin.Rules.errorFunctionZero");
                }
                Ok(result)
            },
            enclosure::error_function,
        ),
        (
            "complementary_error_function",
            |c| {
                let result = zero_rule(c, true)?;
                if matches!(result, RuleOutcome::Replace(_)) {
                    c.cite("Verin.Rules.complementaryErrorFunctionZero");
                }
                Ok(result)
            },
            enclosure::complementary_error_function,
        ),
        (
            "imaginary_error_function",
            |c| {
                let result = zero_rule(c, false)?;
                if matches!(result, RuleOutcome::Replace(_)) {
                    c.cite("Verin.Rules.imaginaryErrorFunctionZero");
                }
                Ok(result)
            },
            enclosure::imaginary_error_function,
        ),
    ];
    for (name, construct, enclosure) in entries {
        let id = builder.function(descriptor(
            name,
            1,
            Some(construct),
            Some(|ctx, _, args| {
                let Ok(f) = ctx.facts(args[0]) else {
                    return Default::default();
                };
                let markers = f.bits.0 & facts::MARKERS;
                if !facts::eligible(&f) {
                    return verin_kernel::Facts {
                        bits: FactBits(markers),
                        ..Default::default()
                    };
                }
                facts::with_bits(
                    if facts::real(&f) {
                        StandardDomain::REALS
                    } else {
                        0
                    },
                    markers,
                )
            }),
        ))?;
        for key in [box_key, point] {
            builder.function_property(id, key, PropertyValue::Native(enclosure))?;
        }
        builder.function_property(id, total, PropertyValue::Flag(true))?;
    }
    Ok(())
}
