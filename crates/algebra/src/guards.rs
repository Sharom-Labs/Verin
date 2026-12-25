//! Guards for definedness an operation removes.
//!
//! When `cancel` divides a common factor out of a denominator, or a
//! denominator moves into a numerator, the input stays undefined where
//! that factor vanished. Each such factor `f` becomes a guard: `x ≠ r`
//! when `f` is linear in one generator, `f ≠ 0` otherwise. Factors that
//! still divide the result's denominator need no guard: the result is
//! already undefined there.

use std::borrow::Cow;

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, Rational};

use crate::convert::{Generators, to_expression};
use crate::error::from_polynomial;
use crate::ring::{
    IntegerPolynomial, as_univariate, divide_exact, from_univariate, gcd, is_constant,
    only_variable, square_free_decomposition, to_rational,
};

/// The guards that keep every zero of `removed` (polynomials whose zeros
/// the input excludes) excluded, beyond the zeros of `kept`.
pub(crate) fn removed_definedness(
    ctx: &Ctx<'_>,
    generators: &Generators,
    removed: &[IntegerPolynomial],
    kept: &IntegerPolynomial,
) -> Result<Vec<Expr>, Error> {
    let kept_is_constant = is_constant(kept);
    let mut pieces: Vec<IntegerPolynomial> = Vec::new();
    for polynomial in removed {
        match polynomial.total_degree() {
            None | Some(0) => continue,
            Some(1) if kept_is_constant => {
                // The removed polynomials are primitive. A linear one is
                // already square-free and irreducible, and a constant
                // denominator excludes none of its zeros. Match the usual
                // positive-leading convention before merging duplicate guards.
                let factor = if polynomial
                    .leading_term()
                    .is_some_and(|(_, c)| c.is_negative())
                {
                    Cow::Owned(polynomial.negate())
                } else {
                    Cow::Borrowed(polynomial)
                };
                if !pieces.contains(factor.as_ref()) {
                    pieces.push(factor.into_owned());
                }
                continue;
            }
            _ => {}
        }
        let (_, factors) = square_free_decomposition(ctx, polynomial)?;
        for (factor, _) in factors {
            let shared = gcd(ctx, &factor, kept)?;
            let rest = divide_exact(ctx, &factor, &shared)?;
            if is_constant(&rest) {
                continue;
            }
            for piece in irreducible_pieces(ctx, &rest)? {
                if !pieces.contains(&piece) {
                    pieces.push(piece);
                }
            }
        }
    }
    let mut conditions = Vec::with_capacity(pieces.len());
    for piece in &pieces {
        conditions.push(nonzero_condition(ctx, generators, piece)?);
    }
    Ok(conditions)
}

/// Irreducible factors of a square-free polynomial in one variable; a
/// multivariate polynomial or an undecided factorization stays whole.
fn irreducible_pieces(
    ctx: &Ctx<'_>,
    polynomial: &IntegerPolynomial,
) -> Result<Vec<IntegerPolynomial>, Error> {
    let Some(index) = only_variable(&[polynomial]) else {
        return Ok(vec![polynomial.clone()]);
    };
    let factorization = match as_univariate(polynomial, index)
        .and_then(|dense| dense.factor(ctx.run()).map_err(from_polynomial))
    {
        Ok(result) => result,
        // Factoring here is only for presentation; a single nonzero
        // condition excludes exactly the same points as these factors.
        Err(error) if error.kind == ErrorKind::SolutionNotFound => {
            return Ok(vec![polynomial.clone()]);
        }
        Err(error) => return Err(error),
    };
    Ok(factorization
        .factors
        .iter()
        .map(|(factor, _)| from_univariate(polynomial.variable_count(), index, factor))
        .collect())
}

/// `x ≠ -b/a` for `a*x + b` in one generator `x`; `f ≠ 0` otherwise.
fn nonzero_condition(
    ctx: &Ctx<'_>,
    generators: &Generators,
    polynomial: &IntegerPolynomial,
) -> Result<Expr, Error> {
    let zero = ctx.integer(Integer::ZERO)?;
    if let (Some(index), Some(1)) = (only_variable(&[polynomial]), polynomial.total_degree()) {
        let dense = as_univariate(polynomial, index)?;
        let root = Rational::new(
            dense.coefficient(0).negate(),
            dense.coefficient(1),
            ctx.run(),
        )?;
        return ctx.construct_builtin(
            BuiltinFunction::NotEqual,
            &[generators.expressions[index], ctx.rational(root)?],
        );
    }
    let expression = to_expression(ctx, generators, &to_rational(ctx, polynomial)?)?;
    ctx.construct_builtin(BuiltinFunction::NotEqual, &[expression, zero])
}
