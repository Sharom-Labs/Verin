//! Exponential and logarithmic integrals, with separate real-axis conventions.
use verin_kernel::{PropertyValue, RegistrationError, RegistryBuilder};

use crate::{descriptor, enclosure};

pub(crate) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    let box_key = builder.property_key(crate::ENCLOSURE);
    let point = builder.property_key(crate::POINT_ENCLOSURE);
    let entries: [(&str, verin_kernel::Implementation); 2] = [
        ("exponential_integral", enclosure::exponential_integral),
        ("logarithmic_integral", enclosure::logarithmic_integral),
    ];
    for (name, implementation) in entries {
        let id = builder.function(descriptor(name, 1, None, None))?;
        for key in [box_key, point] {
            builder.function_property(id, key, PropertyValue::Native(implementation))?;
        }
    }
    Ok(())
}
