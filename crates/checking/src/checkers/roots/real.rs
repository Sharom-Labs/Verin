//! Propose signed Euclidean quotients; the extracted checker verifies
//! signs, all remainders, strict isolation and completeness independently.
use crate::checkers::solutions::{
    attempt,
    witness::{bezout, pack, proposal},
};
use crate::core::{
    closed::{Kind, Op},
    isolation::{self, Chain, Interval, Rows},
    solutions::{Witness, count, horner, substitute},
};
use verin_arithmetic::Rational as Q;
use verin_execution::Run;
use verin_kernel::{Ctx, Error};
use verin_polynomials::{IntegerPolynomial as Poly, PolynomialError, RationalPolynomial as P};

fn suffix(p: P, q: P, lits: &mut Vec<Q>, run: &Run) -> Result<Chain, PolynomialError> {
    if q.is_zero() {
        return Ok(Chain::End);
    }
    let (k, r) = p.divide_with_remainder(&q, run)?;
    Ok(Chain::Step(
        pack(&q, lits),
        pack(&k, lits),
        Box::new(suffix(q, r.negate(), lits, run)?),
    ))
}
struct ProductWitness {
    tree: Kind,
    witness: Witness,
    literals: Vec<Q>,
}

fn product_witness(
    ctx: &Ctx<'_>,
    whole: &Poly,
    factors: &[(&Poly, usize)],
) -> Result<Option<ProductWitness>, Error> {
    let run = ctx.run();
    let mut lits = vec![Q::ONE];
    if !matches!(whole.degree(), Some(1..=48)) {
        return Ok(None);
    }
    let Some(w) = proposal(bezout(P::from_integer_polynomial(whole), &mut lits, run))? else {
        return Ok(None);
    };
    let mut product = Kind::Literal(0);
    for &(q, m) in factors {
        if !matches!(q.degree(), Some(1..=48)) || m > 48 {
            return Ok(None);
        }
        let p = pack(&P::from_integer_polynomial(q), &mut lits);
        let Some(h) = attempt(horner(&p, true, &lits, run))? else {
            return Ok(None);
        };
        for _ in 1..m {
            product = Kind::Binary(
                Op::Multiply,
                Box::new(substitute(&h.tree, &[])),
                Box::new(product),
            );
        }
        product = Kind::Binary(Op::Multiply, Box::new(h.tree), Box::new(product));
    }
    Ok(Some(ProductWitness {
        tree: product,
        witness: w,
        literals: lits,
    }))
}

pub(super) fn distinct_count(
    ctx: &Ctx<'_>,
    whole: &Poly,
    factors: &[(&Poly, usize)],
) -> Result<Option<usize>, Error> {
    let Some(w) = product_witness(ctx, whole, factors)? else {
        return Ok(None);
    };
    attempt(count(w.tree, &w.witness, &w.literals, ctx.run()))
}

pub(super) fn check(
    ctx: &Ctx<'_>,
    whole: &Poly,
    factors: &[(&Poly, usize)],
    ordered: Vec<(&Poly, Interval)>,
) -> Result<bool, Error> {
    if ordered.len() > 48 {
        return Ok(false);
    }
    let Some(ProductWitness {
        tree: product,
        witness: w,
        literals: mut lits,
    }) = product_witness(ctx, whole, factors)?
    else {
        return Ok(false);
    };
    let run = ctx.run();
    let mut rows = Rows::End;
    for (q, a) in ordered.into_iter().rev() {
        let p = P::from_integer_polynomial(q);
        let coeffs = pack(&p, &mut lits);
        let d = p.derivative(run)?;
        let Some(t) = proposal(suffix(p, d, &mut lits, run))? else {
            return Ok(false);
        };
        rows = Rows::More(coeffs, t, a, Box::new(rows));
    }
    let ok = attempt(isolation::verify(product, &w, &rows, &lits, run))?;
    ctx.check()?;
    Ok(ok == Some(true))
}

/// A root node carries an index, not a trusted interval. Reconstruct and
/// certify the entire ordered real list before interpreting the index.
pub(super) fn indexed(ctx: &Ctx<'_>, q: &Poly, index: usize) -> Result<Option<Interval>, Error> {
    if !matches!(q.degree(), Some(1..=48)) {
        return Ok(None);
    }
    // Isolation separates roots, so with a repeated one it never ends.
    if distinct_count(ctx, q, &[(q, 1)])? != q.degree() {
        return Ok(None);
    }
    let Some(areas) = proposal(q.isolate_real_roots(ctx.run()))? else {
        return Ok(None);
    };
    if q.degree() != Some(areas.len()) || index >= areas.len() {
        return Ok(None);
    }
    let ordered = areas
        .iter()
        .map(|a| {
            (
                q,
                Interval {
                    lo: a.lower.clone(),
                    hi: a.upper.clone(),
                },
            )
        })
        .collect();
    if !check(ctx, q, &[(q, 1)], ordered)? {
        return Ok(None);
    }
    let a = &areas[index];
    Ok(Some(Interval {
        lo: a.lower.clone(),
        hi: a.upper.clone(),
    }))
}

pub(super) fn singleton(ctx: &Ctx<'_>, q: &Poly, a: &Interval) -> Result<bool, Error> {
    // As for indexed roots: both packing and the signed remainder chain
    // recurse on degree, which is independent of expression height.
    if !matches!(q.degree(), Some(1..=48)) {
        return Ok(false);
    }
    let run = ctx.run();
    let mut lits = vec![];
    let p = P::from_integer_polynomial(q);
    let coeffs = pack(&p, &mut lits);
    let d = p.derivative(run)?;
    let Some(t) = proposal(suffix(p, d, &mut lits, run))? else {
        return Ok(false);
    };
    Ok(attempt(isolation::isolate(&coeffs, &t, a, &lits, run))? == Some(true))
}
