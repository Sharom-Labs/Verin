//! Witnesses for Liouville obstructions in one rational extension. A
//! refusal anywhere in construction is never itself a negative proof.
use super::*;
use crate::field::RationalField;

pub(crate) fn obstruction(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    if !matches!(ctx.view(x)?, NodeView::Symbol(_)) {
        return Ok(None);
    }
    let mut heads = vec![];
    collect(ctx, &mut Dependence::new(x), e, &mut heads)?;
    let &[(t, u, exp)] = heads.as_slice() else {
        return Ok(None);
    };
    let k = &K::new(ctx, 1);
    let q = &RationalField { ctx };
    let Some(tower::Extension { u, du, fraction: f }) = tower::read(k, x, e, t, u)? else {
        return Ok(None);
    };
    let (un, ud) = base::parts(q, &u)?;
    let (a, d) = rational::lowest_terms(k, &f.numerator, &f.denominator)?;
    let mut witness = vec![un, ud];
    match (a.degree(), d.degree()) {
        (Some(1), Some(0)) if k.is_zero(&a.coefficient(k, 0)) => {
            let (n, d) = base::parts(q, &a.coefficient(k, 1))?;
            if exp {
                // Polynomial exponential RDE: the lower-degree remainder
                // cannot lie in the image over any constant extension.
                if witness[1].degree() != Some(0) {
                    return Ok(None);
                }
                let (v, r) = base::reduce(q, &p::derivative(q, &witness[0])?, &n, &d)?;
                if r.is_zero() {
                    return Ok(None);
                }
                witness.extend([n, d, v]);
            } else {
                // For a proper square-free coefficient the limited
                // integration obstruction is just nonproportionality.
                if n.degree() >= d.degree()
                    || p::gcd(q, &d, &p::derivative(q, &d)?)?.degree() != Some(0)
                    || k.as_rational(&k.divide(&a.coefficient(k, 1), &k.divide(&du, &u)?)?)
                        .is_some()
                {
                    return Ok(None);
                }
                witness.extend([n, d]);
            }
        }
        (Some(0), Some(1)) => {
            // At t=r the residue a/(Dt-r') must be constant.
            let r = k.negate(&d.coefficient(k, 0))?;
            let dt = if exp {
                k.multiply(&du, &r)?
            } else {
                k.divide(&du, &u)?
            };
            let delta = k.subtract(&dt, &base::derive(k, &r)?)?;
            let c = a.coefficient(k, 0);
            if k.is_zero(&delta) || k.as_rational(&k.divide(&c, &delta)?).is_some() {
                return Ok(None);
            }
            let (n, d) = base::parts(q, &c)?;
            let (s, v) = base::parts(q, &r)?;
            witness.extend([n, d, s, v]);
        }
        _ => return Ok(None),
    }
    let mut payload = vec![e, x, t];
    for p in witness {
        let cs = p
            .coefficients()
            .iter()
            .map(|c| b.rational(c))
            .collect::<Result<Vec<_>, _>>()?;
        payload.push(ctx.construct_builtin(B::Tuple, &cs)?);
    }
    Ok(Some(payload))
}
