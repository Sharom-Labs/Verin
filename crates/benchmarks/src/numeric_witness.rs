//! Exact endpoints for independently checking benchmark results.

use verin::*;

// The ordinary preview deliberately truncates digits. The comparison uses
// exact endpoint strings outside the measured region, even at 30,000 digits.
pub fn enclosure_witness(ctx: &Ctx<'_>, result: Expr) -> Result<Vec<[String; 2]>, Error> {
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
    Ok(bounds)
}
