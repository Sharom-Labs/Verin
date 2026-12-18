//! What `factor` and `cancel` claim beyond the identity (R3 in
//! docs/design/checker-extraction.md): a factorization's factors are
//! primitive integer polynomials, irreducible over the rationals in one
//! symbol (by the proved cases of `roots::irreducible`) and
//! square-free otherwise; a cancelled fraction's numerator and denominator
//! are coprime. Only symbols count as independent atoms here (`√2` can be
//! related to other atoms, R1), so other atoms are never decided.

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, NodeView};
use verin_polynomials::IntegerPolynomial;

use super::super::roots::irreducible;
use super::arithmetic::Polynomial;
use super::bezout;
use super::reading::Atoms;
use super::split;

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
    let mut bases = Vec::with_capacity(factors.len());
    for factor in factors {
        let base = match ctx.view(factor)? {
            NodeView::Integer(_) | NodeView::Rational(_) => continue,
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id() => match ctx.view(exponent)? {
                NodeView::Integer(k) if !k.is_zero() && !k.is_negative() => base,
                _ => return Ok(false),
            },
            _ => factor,
        };
        bases.push(base);
    }
    let atoms = Atoms::of(ctx, &bases)?;
    if !atoms.only_symbols(ctx)? {
        return Ok(false);
    }
    let mut polys = Vec::with_capacity(bases.len());
    for base in bases {
        let Some(p) = atoms.polynomial(ctx, base)? else {
            return Ok(false);
        };
        if !proper_factor(ctx, atoms.list.len(), &p)? {
            return Ok(false);
        }
        // Square-free bases can still share a factor. Then the shared
        // factor's multiplicity has been hidden across two bases.
        for q in &polys {
            if !bezout::relative(ctx, atoms.list.len(), &p, q)? {
                return Ok(false);
            }
        }
        polys.push(p);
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
    // A nonzero constant gives a global unit witness, valid even when
    // other atoms are related. Local witnesses require independent symbols.
    let unit = |p: &Polynomial| p.is_constant() && !p.is_zero();
    if !unit(&reading.numerator) && !unit(&reading.denominator) && !atoms.only_symbols(ctx)? {
        return Ok(false);
    }
    bezout::relative(
        ctx,
        atoms.list.len(),
        &reading.numerator,
        &reading.denominator,
    )
}

/// A primitive integer polynomial in symbols, square-free, and
/// irreducible when in one symbol.
fn proper_factor(ctx: &Ctx<'_>, width: usize, p: &Polynomial) -> Result<bool, Error> {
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
    match p.used_atoms().as_slice() {
        &[k] => irreducible_in(ctx, p, k),
        _ => bezout::square_free(ctx, width, p),
    }
}

/// Re-read the coefficients in the only symbol, without relying on the
/// factorizer's output to imply irreducibility.
fn irreducible_in(ctx: &Ctx<'_>, p: &Polynomial, k: usize) -> Result<bool, Error> {
    if p.degree_in(k).is_none_or(|degree| degree > 32) {
        return Ok(false);
    }
    let coefficients = p
        .coefficients_in(k)
        .into_iter()
        .map(|c| c.constant_value().map(|v| v.real.numerator().clone()))
        .collect::<Option<Vec<_>>>();
    let Some(coefficients) = coefficients else {
        return Ok(false);
    };
    irreducible::proved_with_search(ctx, &IntegerPolynomial::new(coefficients))
}
