//! High-precision cases from the Numbers design measurements, using the
//! same native CAS-only measurement boundary as the other workloads.

use verin::*;

use super::text;
use crate::session::{Program, Session};

fn evaluate(session: &Session<'_, '_>, input: &str, digits: u64) -> Result<String, Error> {
    let ctx = session.ctx();
    let value = ctx.parse(input, ParseOptions::default())?;
    let options = NumericOptions {
        digits: Some(Integer::from_u64(digits)),
        ..Default::default()
    };
    let result = session.measure(|| ctx.numeric(value, options))?;
    text(ctx, result)
}

macro_rules! workloads {
    ($($name:ident: $input:literal, $digits:literal;)*) => {
        $(fn $name(session: &Session<'_, '_>) -> Result<String, Error> {
            evaluate(session, $input, $digits)
        })*
        pub(crate) fn programs() -> Vec<(String, Program)> {
            super::prefixed("verin:numeric:", &[$((stringify!($name), $name)),*])
        }
    };
}

workloads! {
    atan_real_1000: "arctan(5/4)", 1_000;
    atan_real_30000: "arctan(5/4)", 30_000;
    atan_coordinate_1000: "arctan(x=-5/4, y=3/8)", 1_000;
    atan_coordinate_30000: "arctan(x=-5/4, y=3/8)", 30_000;
    atan_complex_30000: "arctan(5/4 + 3/8*I)", 30_000;
    asin_complex_30000: "arcsin(3/8 + 5/8*I)", 30_000;
    log_complex_30000: "log(5/4 + 3/8*I)", 30_000;
    power_real_30000: "(5/4)^(3/8)", 30_000;
    power_complex_30000: "(5/4 + 3/8*I)^(3/8 + 5/8*I)", 30_000;
}
