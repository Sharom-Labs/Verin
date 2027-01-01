//! The `subresultants` checker and the `subresultant_sequence` certificate.
//!
//! The claim is `[f, g, S_(d_1 - 1)(f, g), ...]` with `f` the argument of
//! larger degree in the main variable (the first on a tie), `d_k` the
//! degree of element `k`, and the sequence ending at the last nonzero
//! subresultant. The degrees are read exactly, which fixes each `j`; then
//! every element must be the determinantal subresultant `S_j` (the
//! determinant of the Sylvester submatrix with a polynomial last column),
//! and the next one after the last element must vanish. Exactly when the
//! bounded determinant computation succeeds (`VerinProved`), otherwise at
//! sample points, the main variable included (`NumericallyChecked`).

use verin_arithmetic::Integer;
use verin_kernel::{BuiltinFunction, Ctx, Error, EvidenceLevel, Expr, Value};

use super::arithmetic::Polynomial;
use super::resultant::at;
use super::split;
use super::sylvester::{exact_subresultant, point_determinant};
use super::variable::{Expected, InVariable, decide, refuted_exactly};

/// `subresultants(a, b, variable) = [elements...]`.
pub(crate) fn check_subresultants(
    ctx: &Ctx<'_>,
    inputs: &[Value],
    output: &Value,
) -> Result<EvidenceLevel, Error> {
    let ([Value::Expr(a), Value::Expr(b), Value::Expr(variable)], Value::List(items)) =
        (inputs, output)
    else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut elements = Vec::with_capacity(items.len());
    for item in items {
        let Value::Expr(e) = item else {
            return Ok(EvidenceLevel::Unsupported);
        };
        elements.push(*e);
    }
    check(ctx, *a, *b, *variable, &elements, || {
        super::tuple_claim(ctx, inputs, output)
    })
}

/// A `subresultant_sequence` payload: `[a, b, variable, elements...]`.
pub(crate) fn check_subresultant_payload(
    ctx: &Ctx<'_>,
    payload: &[Expr],
) -> Result<EvidenceLevel, Error> {
    let [a, b, variable, elements @ ..] = payload else {
        return Ok(EvidenceLevel::Failed);
    };
    check(ctx, *a, *b, *variable, elements, || {
        ctx.claim_call(BuiltinFunction::Tuple, payload)
    })
}

fn check(
    ctx: &Ctx<'_>,
    a: Expr,
    b: Expr,
    variable: Expr,
    elements: &[Expr],
    claim: impl FnOnce() -> Result<Expr, Error>,
) -> Result<EvidenceLevel, Error> {
    let what = "a subresultant sequence";
    let (a_value, mut given) = split(ctx, a)?;
    let (b_value, b_guards) = split(ctx, b)?;
    given.extend(b_guards);
    let mut values = vec![a_value, b_value];
    for &element in elements {
        values.push(split(ctx, element)?.0);
    }
    let Some(reading) = InVariable::new(ctx, &values, variable)? else {
        return Ok(EvidenceLevel::Unsupported);
    };
    let mut read = Vec::with_capacity(values.len());
    for &value in &values {
        let Some(p) = reading.polynomial(ctx, value)? else {
            return Ok(EvidenceLevel::Unsupported);
        };
        read.push(p);
    }
    // Every degree read here fixes the claim's structure: the inputs' and
    // each element's (R1 in docs/design/checker-extraction.md). An element
    // that is zero as a value also breaks "up to the last nonzero one".
    for (index, p) in read.iter().enumerate() {
        let shown = match index {
            0 | 1 => reading.degree_shown(ctx, p)?,
            _ => reading.degree_shown(ctx, p)? && !p.is_zero(),
        };
        if !shown {
            return Ok(EvidenceLevel::Unsupported);
        }
    }
    let (pa, pb, claimed) = (&read[0], &read[1], &read[2..]);
    let (Some(m), Some(n)) = (reading.degree(pa), reading.degree(pb)) else {
        // One argument zero: the other alone, or nothing.
        let expected: Vec<&Polynomial> = [pa, pb].into_iter().filter(|p| !p.is_zero()).collect();
        let same =
            expected.len() == claimed.len() && expected.iter().zip(claimed).all(|(e, c)| *e == c);
        let (mut kept, mut exact) = (true, true);
        for &element in elements {
            let (value, guards) = split(ctx, element)?;
            kept &= given.iter().all(|g| guards.contains(g));
            // A part that canceled leaves a condition of its own. Whether
            // it is the right one isn't decided here.
            exact &=
                guards.iter().all(|g| given.contains(g)) && !reading.loses_domain(ctx, value)?;
        }
        return if !same || !kept {
            Err(refuted_exactly(claim()?, what))
        } else if exact {
            Ok(EvidenceLevel::VerinProved)
        } else {
            Ok(EvidenceLevel::Inconclusive)
        };
    };
    let (f, g, n) = if m >= n { (pa, pb, n) } else { (pb, pa, m) };
    // The `j` of each element after `g`, and of the vanishing one after
    // the last element.
    let degrees: Vec<Option<usize>> = claimed.iter().map(|p| reading.degree(p)).collect();
    let mut indices = Vec::new();
    let structure = claimed.len() >= 2 && degrees[2..].iter().all(Option::is_some) && {
        let mut fine = true;
        for k in 2..=claimed.len() {
            match degrees[k - 1] {
                Some(d) if d >= 1 && d - 1 < n => indices.push(d - 1),
                Some(0) if k == claimed.len() => {}
                _ => fine = false,
            }
        }
        fine
    };
    if !structure {
        return Err(refuted_exactly(claim()?, what));
    }
    let (fc, gc) = (reading.coefficients(f), reading.coefficients(g));
    let width = reading.width();
    let exact = (|| -> Result<Option<Vec<Polynomial>>, Error> {
        let mut list = vec![f.clone(), g.clone()];
        for &j in &indices {
            let Some(coefficients) = exact_subresultant(&fc, &gc, j, width, ctx)? else {
                return Ok(None);
            };
            list.push(reading.join(&coefficients, ctx)?);
        }
        Ok(Some(list))
    })()?;
    let mut results = elements.to_vec();
    if indices.len() > claimed.len() - 2 {
        // The subresultant after the last element is zero (under the
        // inputs' guards, like every element).
        let zero = ctx.integer(Integer::ZERO)?;
        results.push(match given.is_empty() {
            true => zero,
            false => ctx.guarded(zero, &given)?,
        });
    }
    let mut roots = vec![a, b];
    roots.extend_from_slice(elements);
    let claimed = Expected {
        reading: &reading,
        results,
        given,
        roots,
    };
    let x = reading.variable;
    decide(
        ctx,
        &claimed,
        exact,
        |values| {
            let mut expected = vec![f.evaluate(values, ctx)?, g.evaluate(values, ctx)?];
            let (fv, gv) = (at(&fc, values, ctx)?, at(&gc, values, ctx)?);
            for &j in &indices {
                let Some(det) =
                    point_determinant(fv.clone(), gv.clone(), j, values[x].clone(), ctx)?
                else {
                    return Ok(None);
                };
                expected.push(det);
            }
            Ok(Some(expected))
        },
        claim,
        what,
    )
}
