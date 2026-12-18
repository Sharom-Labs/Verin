//! Render the source and explicit precision of a finished numerical value.
//! The value part of a Float is read exactly; host arithmetic never rounds
//! it while rebuilding the printed form.

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView};

pub(crate) enum Number {
    Float(Integer, Integer, u64),
    Approximation(Expr, &'static str, u64),
}

pub(crate) fn read(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Option<Number>, Error> {
    let integer = |e| match ctx.view(e)? {
        NodeView::Integer(n) => Ok(n),
        _ => Err(Error::new(
            ErrorKind::Internal,
            "invalid stored numeric component",
        )),
    };
    let small = |e| {
        integer(e)?.to_i64().ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                "invalid stored numeric precision or exponent",
            )
        })
    };
    Ok(match (name, args) {
        ("verin.internal.float", [mantissa, exponent, bits]) => {
            let mantissa = integer(*mantissa)?;
            let exp = small(*exponent)?;
            let scale = Integer::from_i64(2).power(exp.unsigned_abs() as u32, ctx.run())?;
            let (num, den) = if exp < 0 {
                (mantissa.clone(), scale)
            } else {
                (mantissa.multiply(&scale, ctx.run())?, Integer::ONE)
            };
            Some(Number::Float(num, den, small(*bits)? as u64))
        }
        ("verin.internal.approximation", [source, precision, _interval]) => {
            let precision = small(*precision)?;
            Some(Number::Approximation(
                *source,
                if precision < 0 { "digits" } else { "bits" },
                precision.unsigned_abs(),
            ))
        }
        _ => None,
    })
}
