//! `inverse`: exact rational or polynomial-domain elimination, with a
//! Cayley–Hamilton fallback. Fractions are reduced when inexpensive; larger
//! cleared systems can keep a shared denominator. The determinant must be
//! nonzero, and an exactly singular matrix raises `SingularMatrix`.
//!
//! The input-entry domain and any additional cancellation guards are retained.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, NodeView, StaticNotation,
    StaticNotations, Truth, Value,
};

use super::{elimination_argument, from_rational, not_square, rational_matrix};
use crate::exact;
use crate::matrix::{Dense, build, read_dense, split_guards, with_guards};
use crate::symbolic::berkowitz::{
    cayley_hamilton_cofactor, characteristic_coefficients, determinant_from,
};
use crate::symbolic::reduction_cases::{boolean, conjunction, under};
use crate::symbolic::{cancel, divide, integer, is_zero, negate, nonzero_condition};

const IS_INVERTIBLE: &str = "is_invertible";

/// The expression fallback may expand non-polynomial entries and invoke
/// an expensive gcd. Even an unlimited enclosing run gets a bounded attempt.
/// Keep unbounded symbolic fallback calls responsive without overriding a
/// time limit already set on the run (including an operation-local limit).
pub(crate) fn with_symbolic_budget<R>(ctx: &Ctx<'_>, compute: impl FnOnce(&Ctx<'_>) -> R) -> R {
    if ctx.run().limits().time_limit.is_some() {
        compute(ctx)
    } else {
        ctx.with_time_budget(std::time::Duration::from_secs(2), compute)
    }
}

static ROWS: [StaticNotation; 1] = [StaticNotation::operation(IS_INVERTIBLE, is_invertible, 0)];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn is_invertible(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(result) = crate::matrix::strict::dispatch(ctx, IS_INVERTIBLE, arguments)? {
        return Ok(result);
    }
    let input = super::expression(IS_INVERTIBLE, arguments, 0)?;
    let (matrix, mut guards) = split_guards(ctx, ctx.force(input)?)?;
    if !crate::deferred::explicit(ctx, matrix)?
        && let Some(shape) = &ctx.facts(matrix)?.domain.shape
        && let [rows, columns] = shape.0.as_slice()
    {
        let square = ctx.construct_builtin(BuiltinFunction::Equal, &[*rows, *columns])?;
        let truth = match verin_core_functions::decide(ctx, square)? {
            Truth::False => Truth::False,
            Truth::True if is_zero(ctx, *rows)? => Truth::True,
            _ if square_product_has_rank_deficit(ctx, matrix)? => Truth::False,
            _ => Truth::Unknown,
        };
        return Ok(Value::Truth(truth));
    }
    let mut dense = read_dense(ctx, IS_INVERTIBLE, matrix)?;
    if !dense.is_square() {
        return Ok(Value::Truth(Truth::False));
    }
    super::normalize_entries(ctx, &mut dense, &mut guards)?;
    dense_invertibility(ctx, &dense, &guards).map(Value::Truth)
}

/// A square product factoring through a strictly smaller space is singular,
/// independently of any facts about its individual entries.
pub(crate) fn square_product_has_rank_deficit(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let NodeView::Call {
        function,
        arguments: [left, right],
    } = ctx.view(e)?
    else {
        return Ok(false);
    };
    if Some(function) != ctx.registry().function("matrix_multiply") {
        return Ok(false);
    }
    let left_shape = &ctx.facts(*left)?.domain.shape;
    let right_shape = &ctx.facts(*right)?.domain.shape;
    let (Some(left_shape), Some(right_shape)) = (left_shape, right_shape) else {
        return Ok(false);
    };
    let ([rows, inner], [shared, columns]) = (left_shape.0.as_slice(), right_shape.0.as_slice())
    else {
        return Ok(false);
    };
    if rows != columns || inner != shared {
        return Ok(false);
    }
    let smaller = ctx.construct_builtin(BuiltinFunction::Less, &[*inner, *rows])?;
    Ok(verin_core_functions::decide(ctx, smaller)? == Truth::True)
}

fn dense_invertibility(ctx: &Ctx<'_>, dense: &Dense, guards: &[Expr]) -> Result<Truth, Error> {
    for &entry in &dense.entries {
        if !ctx.facts(entry)?.is_finite_scalar() {
            return Ok(Truth::Unknown);
        }
    }
    if let Some(truth) = triangular_invertibility(ctx, dense, guards)? {
        return Ok(truth);
    }
    let determinant = super::determinant::determinant_of(ctx, dense)?;
    determinant_nonzero(ctx, determinant, guards)
}

/// The inversion algorithm checks the unconditioned entries. Also reject
/// an inverse when the conditions inherited from the input prove singularity.
pub(crate) fn check_input_conditions(
    ctx: &Ctx<'_>,
    dense: &Dense,
    guards: &[Expr],
) -> Result<(), Error> {
    if !guards.is_empty() && dense_invertibility(ctx, dense, guards)? == Truth::False {
        return Err(singular());
    }
    Ok(())
}

/// No determinant arithmetic is needed for a triangular matrix whose
/// diagonal is provably nonzero, or contains a proved zero.
fn triangular_invertibility(
    ctx: &Ctx<'_>,
    dense: &Dense,
    guards: &[Expr],
) -> Result<Option<Truth>, Error> {
    let (mut upper, mut lower, mut unknown, mut zero) = (true, true, false, false);
    for i in 0..dense.rows {
        ctx.check()?;
        for j in 0..i {
            upper = upper && ctx.facts(dense.entry(i, j))?.bits.contains(FactBits::ZERO);
            lower = lower && ctx.facts(dense.entry(j, i))?.bits.contains(FactBits::ZERO);
            if !upper && !lower {
                return Ok(None);
            }
        }
        let bits = ctx.facts(dense.entry(i, i))?.bits;
        zero |= bits.contains(FactBits::ZERO);
        unknown |= !bits.contains(FactBits::NONZERO);
    }
    if zero {
        return Ok(Some(Truth::False));
    }
    if !unknown {
        return Ok(Some(Truth::True));
    }
    if guards.is_empty() {
        return Ok(None);
    }
    // A condition on one pivot may imply nothing about the other pivots,
    // yet that is enough to prove singularity. Prove the converse only if
    // all pivots are nonzero. If this test is inconclusive, the caller can
    // still decide from a guard involving the determinant as a whole.
    let mut all_nonzero = true;
    for i in 0..dense.rows {
        ctx.check()?;
        match determinant_nonzero(ctx, dense.entry(i, i), guards)? {
            Truth::True => (),
            Truth::False => return Ok(Some(Truth::False)),
            _ => all_nonzero = false,
        }
    }
    Ok(all_nonzero.then_some(Truth::True))
}

/// The determinant may vanish only after using a relation between the
/// entry-domain generators, which polynomial elimination treats as independent.
pub(crate) fn determinant_is_zero(ctx: &Ctx<'_>, determinant: Expr) -> Result<bool, Error> {
    use verin_algebra::zero::{Zero, classify};
    match classify(ctx, determinant)? {
        Zero::Yes => Ok(true),
        Zero::No => Ok(false),
        Zero::Symbolic => {
            let reduced = verin_algebra::zero::normalize(ctx, determinant)?;
            Ok(reduced != determinant && classify(ctx, reduced)? == Zero::Yes)
        }
    }
}

/// Decide nonzeroness on the input domain, not on any extra domain used
/// to compute the determinant.
pub(crate) fn determinant_nonzero(
    ctx: &Ctx<'_>,
    determinant: Expr,
    guards: &[Expr],
) -> Result<Truth, Error> {
    let (determinant, required) = split_guards(ctx, determinant)?;
    if required.iter().any(|condition| !guards.contains(condition)) {
        return Ok(Truth::Unknown);
    }
    use verin_algebra::zero::{Zero, classify};
    match classify(ctx, determinant)? {
        Zero::Yes => return Ok(Truth::False),
        Zero::No => return Ok(Truth::True),
        Zero::Symbolic => {}
    }
    let zero = integer(ctx, 0)?;
    let relation = ctx.construct_builtin(BuiltinFunction::NotEqual, &[determinant, zero])?;
    let decided = if let Some(proved) = boolean(ctx, relation)? {
        Some(proved)
    } else if guards.contains(&relation) {
        Some(true)
    } else if guards.is_empty() {
        None
    } else {
        let equality = ctx.construct_builtin(BuiltinFunction::Equal, &[determinant, zero])?;
        if guards.contains(&equality) {
            Some(false)
        } else if ctx.operation("assume").is_some() {
            let premise = conjunction(ctx, guards)?;
            match under(ctx, relation, premise)? {
                Some(relation) => boolean(ctx, relation)?,
                None => None,
            }
        } else {
            None
        }
    };
    Ok(match decided {
        Some(true) => Truth::True,
        Some(false) => Truth::False,
        None => Truth::Unknown,
    })
}

pub(crate) fn singular() -> Error {
    Error::new(
        ErrorKind::SingularMatrix,
        "the matrix is singular (its determinant is 0), so it has no inverse; linear_solve and null_space handle singular systems",
    )
}

pub(crate) fn inverse_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    if let Some(v) = crate::deferred::shortcut(ctx, "inverse", arguments)? {
        return Ok(Value::Expr(v));
    }

    let (dense, mut guards) = elimination_argument(ctx, "inverse", arguments, 0)?;
    if !dense.is_square() {
        return Err(not_square("inverse", &dense));
    }
    check_input_conditions(ctx, &dense, &guards)?;
    let (inverse, added) = inverse_of(ctx, &dense)?;
    guards.extend(added);
    let inverse = with_guards(ctx, inverse, &guards)?;
    let output = Value::Expr(inverse);
    let matrix = super::expression("inverse", arguments, 0)?;
    crate::certificates::record(ctx, "inverse", arguments, &output, "inverse", || {
        Ok(vec![matrix, inverse])
    })?;
    Ok(output)
}

/// The inverse and the guards it needs.
pub(crate) fn inverse_of(ctx: &Ctx<'_>, dense: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    if let Some(matrix) = rational_matrix(ctx, dense)? {
        // A two-row inverse needs only one reciprocal and the scaled
        // adjugate, not a reduced matrix, a transform and a pivot list.
        if matrix.rows == 2 && matrix.columns == 2 {
            let e = &matrix.entries;
            let run = ctx.run();
            let det = e[0]
                .multiply(&e[3], run)?
                .subtract(&e[1].multiply(&e[2], run)?, run)?;
            if det.is_zero() {
                return Err(singular());
            }
            let scale = det.reciprocal()?;
            let mut inverse = matrix;
            inverse.entries.swap(0, 3);
            for (i, v) in inverse.entries.iter_mut().enumerate() {
                *v = v.multiply(&scale, ctx.run())?;
                if i == 1 || i == 2 {
                    *v = v.negate()
                }
            }
            return Ok((from_rational(ctx, &inverse)?, Vec::new()));
        }
        let inverse = exact::rational::inverse(&matrix, ctx.run())?.ok_or_else(singular)?;
        return Ok((from_rational(ctx, &inverse)?, Vec::new()));
    }
    let n = dense.rows;
    if let Some((entries, guards)) = crate::domain::compute::inverse(ctx, dense)? {
        return Ok((build(ctx, n, n, &entries)?, guards));
    }
    with_symbolic_budget(ctx, |ctx| expression_inverse(ctx, dense))
}

fn expression_inverse(ctx: &Ctx<'_>, dense: &Dense) -> Result<(Expr, Vec<Expr>), Error> {
    let n = dense.rows;
    let coefficients = characteristic_coefficients(ctx, n, &dense.entries)?;
    let determinant = determinant_from(ctx, n, &coefficients)?;
    if determinant_is_zero(ctx, determinant)? {
        return Err(singular());
    }
    // M · B = −c_n · I, so M⁻¹ = B / (−c_n).
    let cofactor = cayley_hamilton_cofactor(ctx, n, &dense.entries, &coefficients)?;
    let scale = negate(ctx, coefficients[n])?;
    let mut entries = Vec::with_capacity(n * n);
    let mut guards: Vec<_> = nonzero_condition(ctx, determinant)?.into_iter().collect();
    for &entry in &cofactor {
        ctx.check()?;
        let (value, conditions) = cancel(ctx, divide(ctx, entry, scale)?)?;
        guards.extend(conditions);
        entries.push(value);
    }
    guarded_entries(ctx, dense, &entries, guards)
}

fn guarded_entries(
    ctx: &Ctx<'_>,
    dense: &Dense,
    entries: &[Expr],
    mut guards: Vec<Expr>,
) -> Result<(Expr, Vec<Expr>), Error> {
    guards.extend(verin_core_functions::generator_guards(
        ctx,
        &dense.entries,
        entries,
    )?);
    Ok((build(ctx, dense.rows, dense.columns, entries)?, guards))
}
