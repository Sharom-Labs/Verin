//! Recover affine squares containing real atoms whose squares may already
//! have been reduced (e.g. a nested root squared inside the expanded input).

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, IdMap, NodeView, Rational, StandardDomain,
};

use super::number;
use crate::rewrite::{factor_slice, product, sum};

pub(in crate::methods::radicals) fn recover(
    ctx: &Ctx<'_>,
    input: Expr,
    terms: &[Expr],
    half: Expr,
) -> Result<Option<Expr>, Error> {
    if !(6..=48).contains(&terms.len()) {
        return Ok(None);
    }
    // Reject ordinary surds (including near-misses for square-class
    // recovery) without allocating a map or doing rational arithmetic.
    let mut mixed = false;
    for &term in terms {
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(term)?
            && function == B::Multiply.id()
        {
            mixed = match arguments {
                [a, b] => {
                    !crate::rewrite::is_number(ctx, *a)? && !crate::rewrite::is_number(ctx, *b)?
                }
                [_, _, _] => true,
                _ => false,
            };
            if mixed {
                break;
            }
        }
    }
    if !mixed {
        return Ok(None);
    }
    let mut linear = IdMap::default();
    let mut edges = Vec::new();
    for term in terms {
        let (mut scale, mut atoms) = (Rational::ONE, [None; 2]);
        for &factor in factor_slice(ctx, term)? {
            if let Some(q) = number(ctx, factor)? {
                scale = q;
            } else if atoms[0].is_none() {
                atoms[0] = Some(factor);
            } else if atoms[1].is_none() {
                atoms[1] = Some(factor);
            } else {
                atoms = [None; 2];
                break;
            }
        }
        match atoms {
            [Some(a), None] => {
                // A canonical power with a literal exponent can be a
                // linear term in a compound atom, not just a diagonal.
                linear.insert(a, scale);
            }
            [Some(a), Some(b)] if a != b && !scale.is_zero() => edges.push((a, b, scale)),
            _ => (),
        }
    }
    let two = Rational::from_i128_ratio(2, 1)?;
    let mut tried = Vec::new();
    let run = ctx.run();
    for (a, b, c_ab) in &edges {
        ctx.check()?;
        let (Some(c_a), Some(c_b)) = (linear.get(a), linear.get(b)) else {
            continue;
        };
        // The linear coefficients are 2*k*a and 2*k*b; the mixed
        // coefficient is 2*a*b. Thus k^2 = c_a*c_b/(2*c_ab).
        let k2 = c_a
            .multiply(c_b, run)?
            .multiply(&two.multiply(c_ab, run)?.reciprocal()?, run)?;
        if k2.signum() <= 0 || tried.contains(&k2) {
            continue;
        }
        let Some(k) = number(ctx, ctx.power(ctx.rational(k2.clone())?, half)?)? else {
            continue;
        };
        tried.push(k2.clone());
        let twice_k = two.multiply(&k, run)?;
        let scale = twice_k.reciprocal()?;
        let twice_k2 = two.multiply(&k2, run)?;
        let mut root = vec![ctx.rational(k)?];
        let mut used = IdMap::default();
        for (x, y, mixed) in &edges {
            let (Some(p), Some(q)) = (linear.get(x), linear.get(y)) else {
                continue;
            };
            if p.multiply(q, run)? != mixed.multiply(&twice_k2, run)? {
                continue;
            }
            for (&atom, coefficient) in [(x, p), (y, q)] {
                if used.insert(atom, ()).is_none() {
                    let facts = ctx.facts(atom)?;
                    if !facts.is_finite_scalar()
                        || !facts.domain.standard.contains(StandardDomain::REALS)
                    {
                        return Ok(None);
                    }
                    root.push(product(
                        ctx,
                        &[ctx.rational(coefficient.multiply(&scale, run)?)?, atom],
                    )?);
                }
            }
        }
        if root.len() > 12 {
            continue;
        }
        let z = sum(ctx, &root)?;
        let output = ctx.construct_builtin(B::Magnitude, &[z])?;
        if verin_checking::exact_simplification(ctx, input, output)? {
            return Ok(Some(output));
        }
    }
    Ok(None)
}
