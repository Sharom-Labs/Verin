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
    if std::env::var_os("VERIN_MATHEMATICA_WITNESS").is_some() {
        return enclosure_witness(ctx, result);
    }
    text(ctx, result)
}

// The ordinary preview deliberately truncates digits. The comparison uses
// exact endpoint strings outside the measured region, even at 30,000 digits.
fn enclosure_witness(ctx: &Ctx<'_>, result: Expr) -> Result<String, Error> {
    fn invalid() -> Error {
        Error::new(ErrorKind::Internal, "expected an exact numeric enclosure")
    }
    let enclosure = ctx.enclosure(result, EnclosureOptions::default())?;
    let parts = match ctx.view(enclosure)? {
        NodeView::Call {
            function,
            arguments: [real, imaginary],
        } if ctx.registry().function("ComplexInterval") == Some(function) => {
            vec![*real, *imaginary]
        }
        _ => vec![enclosure],
    };
    let mut bounds = Vec::with_capacity(parts.len());
    for part in parts {
        let NodeView::Call {
            function,
            arguments: [lo, hi, _, _],
        } = ctx.view(part)?
        else {
            return Err(invalid());
        };
        if ctx.registry().function("Interval") != Some(function) {
            return Err(invalid());
        }
        let endpoint = |e| match ctx.view(e)? {
            NodeView::Integer(i) => Ok(i.to_string()),
            NodeView::Rational(q) => Ok(q.to_string()),
            _ => Err(invalid()),
        };
        bounds.push([endpoint(*lo)?, endpoint(*hi)?]);
    }
    Ok(serde_json::json!(bounds).to_string())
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
    neighbor_exp_real_50: "exp(5/4)", 50;
    neighbor_exp_real_250: "exp(5/4)", 250;
    neighbor_exp_real_1000: "exp(5/4)", 1_000;
    neighbor_exp_real_30000: "exp(5/4)", 30_000;
    neighbor_exp_complex_50: "exp(5/4+3/8*I)", 50;
    neighbor_exp_complex_250: "exp(5/4+3/8*I)", 250;
    neighbor_exp_complex_1000: "exp(5/4+3/8*I)", 1_000;
    neighbor_exp_complex_30000: "exp(5/4+3/8*I)", 30_000;
    neighbor_exp_algebraic_50: "exp(sqrt(2))", 50;
    neighbor_exp_algebraic_250: "exp(sqrt(2))", 250;
    neighbor_exp_algebraic_1000: "exp(sqrt(2))", 1_000;
    neighbor_exp_algebraic_30000: "exp(sqrt(2))", 30_000;
    neighbor_sin_real_50: "sin(5/4)", 50;
    neighbor_sin_real_250: "sin(5/4)", 250;
    neighbor_sin_real_1000: "sin(5/4)", 1_000;
    neighbor_sin_real_30000: "sin(5/4)", 30_000;
    neighbor_cos_complex_50: "cos(5/4+3/8*I)", 50;
    neighbor_cos_complex_250: "cos(5/4+3/8*I)", 250;
    neighbor_cos_complex_1000: "cos(5/4+3/8*I)", 1_000;
    neighbor_cos_complex_30000: "cos(5/4+3/8*I)", 30_000;
    neighbor_sin_algebraic_50: "sin(sqrt(2))", 50;
    neighbor_sin_algebraic_250: "sin(sqrt(2))", 250;
    neighbor_sin_algebraic_1000: "sin(sqrt(2))", 1_000;
    neighbor_sin_algebraic_30000: "sin(sqrt(2))", 30_000;
    neighbor_sqrt_real_50: "sqrt(5/4)", 50;
    neighbor_sqrt_real_250: "sqrt(5/4)", 250;
    neighbor_sqrt_real_1000: "sqrt(5/4)", 1_000;
    neighbor_sqrt_real_30000: "sqrt(5/4)", 30_000;
    neighbor_sqrt_complex_50: "sqrt(5/4+3/8*I)", 50;
    neighbor_sqrt_complex_250: "sqrt(5/4+3/8*I)", 250;
    neighbor_sqrt_complex_1000: "sqrt(5/4+3/8*I)", 1_000;
    neighbor_sqrt_complex_30000: "sqrt(5/4+3/8*I)", 30_000;
    neighbor_cube_root_50: "(5/4)^(1/3)", 50;
    neighbor_cube_root_250: "(5/4)^(1/3)", 250;
    neighbor_cube_root_1000: "(5/4)^(1/3)", 1_000;
    neighbor_cube_root_30000: "(5/4)^(1/3)", 30_000;
    neighbor_gamma_half_50: "gamma(3/2)", 50;
    neighbor_gamma_half_250: "gamma(3/2)", 250;
    neighbor_gamma_half_1000: "gamma(3/2)", 1_000;
    neighbor_gamma_half_30000: "gamma(3/2)", 30_000;
    neighbor_power_real_50: "(5/4)^(3/8)", 50;
    neighbor_power_real_250: "(5/4)^(3/8)", 250;
    neighbor_power_real_1000: "(5/4)^(3/8)", 1_000;
    neighbor_atan_algebraic_5000: "arctan(sqrt(2)/4)", 5_000;
    neighbor_atan_algebraic_30000: "arctan(sqrt(2)/4)", 30_000;
    neighbor_log_algebraic_5000: "log((sqrt(2)+1)/3)", 5_000;
    neighbor_log_algebraic_30000: "log((sqrt(2)+1)/3)", 30_000;
}
