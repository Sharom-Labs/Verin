//! The `degree` checker and certificate: the reference reading recomputes
//! the total degree in the listed variables exactly (`VerinProved`), or
//! refutes it.

use std::collections::BTreeMap;

use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::nonzero::nonzero_by_value;
use super::reading::Atoms;
use super::split;
use super::variable::refuted_exactly;
use crate::core::algebra;

/// `degree(expression, variables) = degree`.
pub(crate) fn check_degree(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(expression), Value::List(items)], Value::Integer(degree)) = (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut variables = Vec::with_capacity(items.len());
    for item in items {
        let Value::Expr(variable) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        variables.push(*variable);
    }
    let Some(claimed) = degree.to_i64() else {
        return Ok(EvidenceLevel::Unsupported);
    };
    check(ctx, *expression, &variables, claimed, || {
        super::tuple_claim(ctx, inputs, output)
    })
}

/// A `degree` payload: `[expression, tuple(variables...), degree]`.
pub(crate) fn check_degree_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let &[expression, variables, degree] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    let (
        NodeView::Call {
            function,
            arguments: variables,
        },
        NodeView::Integer(degree),
    ) = (ctx.view(variables)?, ctx.view(degree)?)
    else {
        return Ok(EvidenceLevel::Failed);
    };
    let Some(claimed) = degree.to_i64() else {
        return Ok(EvidenceLevel::Failed);
    };
    if function != BuiltinFunction::Tuple.id() {
        return Ok(EvidenceLevel::Failed);
    }
    check(ctx, expression, variables, claimed, || {
        ctx.claim_call(BuiltinFunction::Tuple, payload)
    })
}

fn check(
    ctx: &Ctx<'_>,
    expression: Expr,
    variables: &[Expr],
    claimed: i64,
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let (value, _) = split(ctx, expression)?;
    let atoms = Atoms::of(ctx, &[value])?;
    if !crate::scalars::finite_symbols(ctx, &atoms.list)? {
        return Ok(EvidenceLevel::Unsupported);
    }
    let Some(polynomial) = atoms.polynomial(ctx, value)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if polynomial.is_zero() {
        return Ok(EvidenceLevel::Unsupported);
    }
    // A variable inside another atom (`x^5000`, `sin(x)`) is not decided
    // here (B8 in docs/design/checker-extraction.md).
    for &variable in variables {
        if atoms.hides(ctx, variable)? {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    // A variable that is not an atom of the expression does not occur.
    let mut indices: Vec<usize> = variables
        .iter()
        .filter_map(|&variable| atoms.index_of(variable))
        .collect();
    indices.sort_unstable();
    indices.dedup();
    // A variable that is not a symbol (`√2`) can be related to the
    // coefficients' atoms (R1 in docs/design/checker-extraction.md).
    for &index in &indices {
        if !matches!(ctx.view(atoms.list[index])?, NodeView::Symbol(_)) {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    let orders = orders(&polynomial, &indices);
    let Some(degree) = shown_degree(ctx, &atoms, &polynomial, &indices, &orders)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    if u64::try_from(claimed)
        .is_ok_and(|claimed| algebra::degree_certificate(&orders, Some(degree), claimed))
    {
        Ok(EvidenceLevel::VerinProved)
    } else {
        Err(refuted_exactly(claim()?, "a degree"))
    }
}

/// The total degree in the atoms `indices`, when it is the value's: some
/// coefficient of a top-degree monomial in them is nonzero as a value, not
/// only as a polynomial in atoms that may be related, such as `√2` in
/// `x + ((1 + √2)^2 - 3 - 2√2) x^5` (R1). `None` when not shown.
fn shown_degree(
    ctx: &Ctx<'_>,
    atoms: &Atoms,
    polynomial: &Polynomial,
    indices: &[usize],
    orders: &[u64],
) -> Result<Option<u64>, Error> {
    let degree = algebra::degree(orders);
    // A nonzero coefficient in independent symbols cannot vanish
    // identically. Only build the coefficient polynomials for other atoms.
    if atoms.only_symbols(ctx)? {
        return Ok(Some(degree));
    }
    let width = atoms.list.len();
    let mut coefficients: BTreeMap<Vec<u32>, Polynomial> = BTreeMap::new();
    for (exponents, value) in polynomial.terms() {
        let in_variables: Vec<u32> = indices.iter().map(|&k| exponents[k]).collect();
        if in_variables.iter().map(|&e| u64::from(e)).sum::<u64>() != degree {
            continue;
        }
        let mut rest = exponents.clone();
        for &k in indices {
            rest[k] = 0;
        }
        let term = Polynomial::monomial(rest).scale(value, ctx)?;
        let entry = coefficients
            .entry(in_variables)
            .or_insert_with(|| Polynomial::constant(width, Gaussian::ZERO));
        *entry = entry.add(&term, ctx)?;
    }
    for coefficient in coefficients.values() {
        if nonzero_by_value(ctx, &atoms.list, coefficient)? {
            return Ok(Some(degree));
        }
    }
    Ok(None)
}

fn orders(p: &Polynomial, indices: &[usize]) -> Vec<u64> {
    p.terms()
        .map(|(powers, _)| indices.iter().map(|&k| u64::from(powers[k])).sum())
        .collect()
}
