//! What `factor` and `cancel` claim beyond the identity (R3 in
//! docs/design/checker-extraction.md): a factorization's factors are
//! primitive integer polynomials, irreducible over the rationals in one
//! symbol (by the replayable witness of `roots::irreducible`) and
//! square-free otherwise; a cancelled fraction's numerator and denominator
//! are coprime. Only symbols count as independent atoms here (`√2` can be
//! related to other atoms, R1), so other atoms are never decided.

use cedar_arithmetic::Integer;
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};
use cedar_polynomials::IntegerPolynomial;

use super::super::gaussian::Gaussian;
use super::super::roots::{irreducible, witness};
use super::arithmetic::Polynomial;
use super::coprime::coprime;
use super::reading::Atoms;
use super::split;

/// Above this degree irreducibility is not searched for (fail closed).
const LARGEST_DEGREE: usize = 64;
/// Above this many modular factors the recombination check is skipped.
const MOST_PARTS: usize = 12;
/// Directions tried for the square-free test.
const DIRECTIONS: i64 = 4;

/// Whether `result` is shown to be a rational constant times integer
/// powers of primitive integer polynomials, irreducible when in one
/// symbol and square-free otherwise. `false` means "not shown".
pub(crate) fn factored(ctx: &Ctx<'_>, result: Expr) -> Result<bool, Error> {
    let (value, _) = split(ctx, result)?;
    let factors = match ctx.view(value)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
        _ => vec![value],
    };
    for factor in factors {
        let base = match ctx.view(factor)? {
            NodeView::Integer(_) | NodeView::Rational(_) => continue,
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id()
                && matches!(ctx.view(exponent)?, NodeView::Integer(_)) =>
            {
                base
            }
            _ => factor,
        };
        if !proper_factor(ctx, base)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `result`'s numerator and denominator are shown coprime.
pub(crate) fn lowest_terms(ctx: &Ctx<'_>, result: Expr) -> Result<bool, Error> {
    let (value, _) = split(ctx, result)?;
    let atoms = Atoms::of(ctx, &[value])?;
    let Some(reading) = atoms.read(ctx, value)? else {
        return Ok(false);
    };
    Ok(coprime(ctx, &atoms.list, &reading.numerator, &reading.denominator)? == Some(true))
}

/// A primitive integer polynomial in symbols, square-free, and
/// irreducible when in one symbol.
fn proper_factor(ctx: &Ctx<'_>, factor: Expr) -> Result<bool, Error> {
    let atoms = Atoms::of(ctx, &[factor])?;
    let Some(p) = atoms.polynomial(ctx, factor)? else {
        return Ok(false);
    };
    for &atom in &atoms.list {
        if !matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
            return Ok(false);
        }
    }
    let mut content = Integer::ZERO;
    for (_, c) in p.terms() {
        if !c.imaginary.is_zero() || !c.real.is_integer() {
            return Ok(false);
        }
        content = content.gcd(c.real.numerator(), ctx.run())?;
    }
    if content != Integer::ONE || p.is_constant() {
        return Ok(false);
    }
    // Linear polynomials are irreducible.
    if p.total_degree() == 1 {
        return Ok(true);
    }
    if !square_free(ctx, &atoms.list, &p)? {
        return Ok(false);
    }
    match p.used_atoms().as_slice() {
        &[k] => irreducible_in(ctx, &p, k),
        _ => Ok(true),
    }
}

/// A repeated factor divides every derivative of `p`, so `p` coprime to a
/// directional derivative shows it square-free.
fn square_free(ctx: &Ctx<'_>, atoms: &[Expr], p: &Polynomial) -> Result<bool, Error> {
    let width = atoms.len();
    for direction in 1..=DIRECTIONS {
        let mut derivative = Polynomial::constant(width, Gaussian::ZERO);
        for (exponents, value) in p.terms() {
            for k in 0..width {
                if exponents[k] == 0 {
                    continue;
                }
                let weight = (1 + (direction * (k as i64 + 1)) % 11) * i64::from(exponents[k]);
                let mut lowered = exponents.clone();
                lowered[k] -= 1;
                let term = Polynomial::monomial(lowered).scale(
                    &value.multiply(&Gaussian::from_i64(weight), ctx.run())?,
                    ctx,
                )?;
                derivative = derivative.add(&term, ctx)?;
            }
        }
        if coprime(ctx, atoms, p, &derivative)? == Some(true) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `p`, square-free and primitive in the one atom `k`, is irreducible
/// over the rationals: by a witness found here and checked by
/// `roots::irreducible`, independently of the search.
fn irreducible_in(ctx: &Ctx<'_>, p: &Polynomial, k: usize) -> Result<bool, Error> {
    let mut coefficients = Vec::new();
    for c in p.coefficients_in(k) {
        match c.constant_value() {
            Some(value) => coefficients.push(value.real.numerator().clone()),
            None => return Ok(false),
        }
    }
    let mut f = IntegerPolynomial::new(coefficients);
    if f.degree().is_none_or(|degree| degree > LARGEST_DEGREE) {
        return Ok(false);
    }
    if f.leading_coefficient().is_negative() {
        f = f.negate();
    }
    let (prime, parts) = witness::witness(ctx, &f)?;
    if parts.len() > MOST_PARTS {
        return Ok(false);
    }
    irreducible::check(ctx, &f, prime, &parts)
}
