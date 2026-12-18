//! Exact IAU 2015 B3 conventions. In particular a nominal mass parameter
//! means GM, not a body's mass in kilograms.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer};

use crate::Dimension;

/// Nominal solar and planetary constants, as exact SI quantities. These
/// are Rust selectors; public adapter spellings are not yet approved.
#[derive(Clone, Copy, Debug)]
pub enum Nominal {
    SolarRadius,
    SolarIrradiance,
    SolarLuminosity,
    SolarEffectiveTemperature,
    SolarMassParameter,
    EarthEquatorialRadius,
    EarthPolarRadius,
    EarthMassParameter,
    JupiterEquatorialRadius,
    JupiterPolarRadius,
    JupiterMassParameter,
}

impl Nominal {
    pub fn quantity(self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        let name = match self {
            Self::SolarRadius => "SolarRadius",
            Self::SolarIrradiance => "SolarIrradiance",
            Self::SolarLuminosity => "SolarLuminosity",
            Self::SolarEffectiveTemperature => "SolarEffectiveTemperature",
            Self::SolarMassParameter => "SolarMassParameter",
            Self::EarthEquatorialRadius => "EarthEquatorialRadius",
            Self::EarthPolarRadius => "EarthPolarRadius",
            Self::EarthMassParameter => "EarthMassParameter",
            Self::JupiterEquatorialRadius => "JupiterEquatorialRadius",
            Self::JupiterPolarRadius => "JupiterPolarRadius",
            Self::JupiterMassParameter => "JupiterMassParameter",
        };
        let mut rows: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/nominal.bin"));
        while let Some((&length, row)) = rows.split_first() {
            let (identifier, row) = row.split_at(usize::from(length));
            let (dimension, row) = row
                .split_first_chunk::<7>()
                .expect("validated IAU dimensions");
            let (magnitude, tail) = row
                .split_first_chunk::<16>()
                .expect("validated IAU magnitude");
            if identifier == name.as_bytes() {
                let dimension = Dimension::from_integers(
                    dimension.map(|byte| i32::from(i8::from_le_bytes([byte]))),
                );
                let magnitude = ctx.integer(Integer::from_i128(i128::from_le_bytes(*magnitude)))?;
                return ctx.multiply(
                    magnitude,
                    crate::conversion::coherent_axes(ctx, dimension, 0, 0)?,
                );
            }
            rows = tail;
        }
        Err(Error::new(
            ErrorKind::Internal,
            format!("the IAU table is missing {name}"),
        ))
    }
}
