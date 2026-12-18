//! Whether a coefficient is nonzero as a value, not only as a polynomial
//! in the atoms.
//!
//! The reading treats every non-arithmetic part as an independent atom.
//! That is sound for identities (equal polynomials are equal for every
//! value of the atoms), but not for leading coefficients and degrees:
//! `√2` reads as an atom `t`, so `(1 + √2)^2 - 3 - 2√2` reads as `t^2 - 2`,
//! a nonzero polynomial whose value is zero (R1 in
//! docs/design/checker-extraction.md). Symbols are independent (the claims
//! treat them as coefficients), so a nonzero polynomial in symbols alone
//! is nonzero; any other atom must be shown nonzero by its value at a
//! sample point, exactly or by a box excluding zero.

use cedar_kernel::{Ctx, Error, Expr, NodeView};

use super::super::evaluate::Evaluation;
use super::super::gaussian::Gaussian;
use super::super::points::applies_declared_function;
use super::super::sampling::at_some_point;
use super::super::undefined::Term;
use super::arithmetic::Polynomial;

/// Beyond this total degree the value is not evaluated (fail closed).
const LARGEST_DEGREE: u64 = 256;

/// Whether `p`, a polynomial in `atoms`, is nonzero as a value: for some
/// values of the symbols (the claims' generic coefficients), never only as
/// a polynomial in related atoms. `false` means "not shown", never "zero".
pub(crate) fn nonzero_by_value(
    ctx: &Ctx<'_>,
    atoms: &[Expr],
    p: &Polynomial,
) -> Result<bool, Error> {
    if p.is_zero() {
        return Ok(false);
    }
    let used_atoms = p.used_atoms();
    let used: Vec<Expr> = used_atoms.iter().map(|&k| atoms[k]).collect();
    let mut only_symbols = true;
    for &atom in &used {
        only_symbols &= matches!(ctx.view(atom)?, NodeView::Symbol(_));
    }
    if only_symbols {
        return Ok(true);
    }
    // A declared function's samples are random functions: a nonzero
    // sample says nothing (B3).
    if p.total_degree() > LARGEST_DEGREE || applies_declared_function(ctx, &used)? {
        return Ok(false);
    }
    let terms: Vec<Term> = p.terms().map(|(e, c)| (e.clone(), c.clone())).collect();
    at_some_point(ctx, &used, |evaluator| {
        // Unused atoms have exponent zero everywhere: any value will do.
        let mut values = vec![Evaluation::Value(Gaussian::ZERO); atoms.len()];
        for &index in &used_atoms {
            let value = evaluator.value(atoms[index])?;
            if !value.is_value() {
                return Ok(false);
            }
            values[index] = value;
        }
        Ok(match evaluator.polynomial(&terms, &values)? {
            Evaluation::Value(value) => !value.is_zero(),
            Evaluation::Approximate(value) => !value.contains_zero(),
            _ => false,
        })
    })
}
