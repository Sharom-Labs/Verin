//! Indexed embeddings for clients that also need the characteristic factors.

use verin_kernel::{Ctx, Error, Expr, Integer, Rational};
use verin_polynomials::IntegerPolynomial;

use crate::{cache, function::root_function, polynomial_error, reading};

/// Complete factorization of a polynomial with rational coefficients in
/// ascending degree order. Each factor is primitive and irreducible.
pub fn factor_coefficients(
    ctx: &Ctx<'_>,
    coefficients: &[Rational],
) -> Result<Vec<(IntegerPolynomial, usize)>, Error> {
    let p = reading::integer_form(ctx, coefficients)?;
    let factors = p.factor(ctx.run()).map_err(polynomial_error)?.factors;
    for (factor, _) in &factors {
        cache::remember_irreducible(factor);
    }
    Ok(factors)
}

/// Number of real embeddings of this factor. Real embeddings come first in
/// the existing `root` index order.
pub fn real_embedding_count(ctx: &Ctx<'_>, p: &IntegerPolynomial) -> Result<usize, Error> {
    if p.degree() == Some(1) {
        return Ok(1);
    }
    cache::with_real_only(ctx, p, <[_]>::len)
}

/// Construct one indexed embedding. This goes through the normal `root`
/// construction, which also handles rational and radical normal forms.
pub fn embedding(ctx: &Ctx<'_>, p: &IntegerPolynomial, index: usize) -> Result<Expr, Error> {
    if p.degree() == Some(1) && index == 0 {
        return ctx.rational(Rational::new(
            p.coefficient(0).negate(),
            p.coefficient(1),
            ctx.run(),
        )?);
    }
    let index = ctx.integer(Integer::from_u64(index as u64))?;
    ctx.construct(root_function(ctx)?, &[reading::lambda_of(ctx, p)?, index])
}

/// Prove that a finite scalar vanishes by finding the relation `X = 0` in
/// the exact algebraic quotient. A failed or unsupported reduction is not
/// proof of nonzeroness.
pub fn proves_zero(ctx: &Ctx<'_>, value: Expr) -> Result<bool, Error> {
    if !ctx.facts(value)?.is_finite_scalar() {
        return Ok(false);
    }
    use verin_checking::checkers::roots::quotient::bounded_annihilator;
    match bounded_annihilator(ctx, value, 1) {
        Ok(relation) if relation.degree() == Some(1) => {
            return Ok(relation.coefficient(0).is_zero());
        }
        _ => ctx.check()?,
    }
    // Independent generators may yield a relation with several roots even
    // though this embedding is exactly zero. Exclude the other roots with
    // the checker's bounded algebraic enclosure proof.
    verin_checking::checkers::exact_algebraic_zero(ctx, value)
}

/// Prove the order of two real algebraic expressions. Enclosures resolve
/// separated values cheaply; exact composition resolves equal values too.
pub fn compare_real(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<std::cmp::Ordering, Error> {
    use std::cmp::Ordering;
    use verin_kernel::{ErrorKind, FactBits, NodeView, Value};

    if a == b {
        return Ok(Ordering::Equal);
    }
    let difference = ctx.add(a, ctx.multiply(ctx.integer(Integer::from_i64(-1))?, b)?)?;
    let sign = |e| -> Result<Option<Ordering>, Error> {
        match ctx.view(e)? {
            NodeView::Integer(n) => return Ok(Some(n.cmp(&Integer::ZERO))),
            NodeView::Rational(n) => return Ok(Some(n.cmp(&Rational::ZERO))),
            _ => {}
        }
        let facts = ctx.facts(e)?;
        Ok(if facts.bits.contains(FactBits::POSITIVE) {
            Some(Ordering::Greater)
        } else if facts.bits.contains(FactBits::NEGATIVE) {
            Some(Ordering::Less)
        } else {
            None
        })
    };
    if let Some(order) = sign(difference)? {
        return Ok(order);
    }
    if let Some(box_) = verin_checking::checkers::roots::minimal::area(ctx, difference, 48)? {
        if box_.real_lower > Rational::ZERO {
            return Ok(Ordering::Greater);
        }
        if box_.real_upper < Rational::ZERO {
            return Ok(Ordering::Less);
        }
    }
    if let Value::Expr(root) = crate::minimal::to_root(ctx, &[Value::Expr(difference)])?
        && let Some(order) = sign(root)?
    {
        return Ok(order);
    }
    Err(Error::new(
        ErrorKind::PrecisionNotReached,
        "could not prove the order of two spectral values",
    ))
}
