//! Exact replay of small characteristic polynomials over declared Z and Q.

use verin_arithmetic::Rational;
use verin_kernel::{Ctx, Error, EvidenceLevel, Expr, NodeView, Value};

use super::arithmetic::{PointMatrix, row_reduce};
use super::{Gaussian, Verdict, rows, run_check};

/// An independent determinant oracle for both characteristic result forms.
pub(super) fn shifted_determinant(
    ctx: &Ctx<'_>,
    a: &PointMatrix,
    t: &Gaussian,
) -> Result<Gaussian, Error> {
    let mut shifted = a.clone();
    for row in 0..a.rows {
        for column in 0..a.columns {
            let entry = a.at(row, column).negate();
            shifted.entries[row * a.columns + column] = if row == column {
                t.add(&entry, ctx.run())?
            } else {
                entry
            };
        }
    }
    Ok(row_reduce(&shifted, ctx.run())?.determinant)
}

fn scalar(ctx: &Ctx<'_>, e: Expr, integers: bool) -> Result<Option<Gaussian>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(n) => Some(Gaussian::real(Rational::from_integer(n.clone()))),
        NodeView::Rational(q) if !integers => Some(Gaussian::real(q.clone())),
        _ => None,
    })
}

/// Check the transported polynomial, not a call to the operation that produced it.
/// For degree at most n, n+1 distinct exact evaluations prove equality with
/// det(tI − A) in Q[t], and the embedding Z[t] into Q[t] is injective.
pub(super) fn check_formal(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
    matrix: Expr,
    variable: Expr,
    result: Expr,
) -> Result<EvidenceLevel, Error> {
    let unsupported = EvidenceLevel::Unsupported;
    let NodeView::Call {
        function,
        arguments: [domain, body],
    } = ctx.view(matrix)?
    else {
        return Ok(unsupported);
    };
    if Some(function) != ctx.registry().function("matrix_in_ring") {
        return Ok(unsupported);
    }
    let NodeView::Call {
        function,
        arguments: [],
    } = ctx.view(*domain)?
    else {
        return Ok(unsupported);
    };
    let integers = Some(function) == ctx.registry().function("Integers");
    if !integers && Some(function) != ctx.registry().function("Rationals") {
        return Ok(unsupported);
    }
    let Some(rows) = rows(ctx, *body)? else {
        return Ok(unsupported);
    };
    let n = rows.len();
    // Bound the cost of doing n+1 eliminations; leave other cases to future checkers.
    if !(1..=8).contains(&n) || rows.iter().any(|row| row.len() != n) {
        return Ok(unsupported);
    }
    let mut entries = Vec::with_capacity(n * n);
    for &entry in rows.into_iter().flatten() {
        let Some(value) = scalar(ctx, entry, integers)? else {
            return Ok(unsupported);
        };
        entries.push(value);
    }
    let a = PointMatrix {
        rows: n,
        columns: n,
        entries,
    };

    let Some(values) = verin_algebra::rational_scoped_coefficients(ctx, result, variable)? else {
        return Ok(unsupported);
    };
    // The common reader checks the scope label and its Z or Q coefficients.
    // A matrix claim additionally requires the ring to match its entry domain.
    let NodeView::Call {
        arguments: [ring, ..],
        ..
    } = ctx.view(result)?
    else {
        return Ok(unsupported);
    };
    let NodeView::Call {
        arguments: [base, _],
        ..
    } = ctx.view(*ring)?
    else {
        return Ok(unsupported);
    };
    run_check(
        ctx,
        "characteristic_polynomial",
        inputs,
        output,
        &[matrix, result],
        |_| {
            if *base != *domain || values.len() != n + 1 || values.last() != Some(&Rational::ONE) {
                return Ok(Verdict::Fails);
            }
            for i in 0..=n {
                let t = Gaussian::from_i64(i as i64);
                let mut value = Gaussian::ZERO;
                for c in values.iter().rev() {
                    value = value
                        .multiply(&t, ctx.run())?
                        .add(&Gaussian::real(c.clone()), ctx.run())?;
                }
                if shifted_determinant(ctx, &a, &t)? != value {
                    return Ok(Verdict::Fails);
                }
            }
            Ok(Verdict::Holds)
        },
    )
}
