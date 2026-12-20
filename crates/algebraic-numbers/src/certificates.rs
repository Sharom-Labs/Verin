//! Certificates, recorded as steps while recording is on. Kind
//! `root_isolation` (format version 2), payload
//! `[p, selection, tuple(values...), order, factor..., input, variable]`:
//!
//! - `p`: the polynomial as `#1 ↦ p(#1)` (primitive, positive leading
//!   coefficient);
//! - `selection`: `-1` all roots, `-2` the real roots, `n ≥ 0` the root at
//!   index `n` (counted with multiplicity);
//! - `values`: the result's values;
//! - `order`: `tuple(tuple(i, k)...)`, the distinct roots in root order,
//!   each the `k`th root of factor `i`;
//! - each factor `tuple(#1 ↦ q(#1), multiplicity, box...)`: `p = Π q^m`,
//!   with an isolating box for each root of `q` in its root order, a real
//!   interval as `tuple(lower, upper)`, a complex box as `tuple(real lower,
//!   real upper, imaginary lower, imaginary upper)`.
//!
//! `input` and `variable` are the original polynomial expression and symbol.
//! The checker independently reads them and confirms the polynomial, the
//! product, square-free and coprime factors, one root per box by Sturm and
//! winding counts, the order from separated boxes, and each value as the
//! root it stands for.

use verin_kernel::{
    BuiltinFunction, Certificate, Ctx, Error, Expr, IdMap, Integer, Rational, RuleTheorem, Step,
    Value,
};

use verin_polynomials::{ComplexBox, IntegerPolynomial, RootLocation, compare_roots};

use crate::order::ordered_roots;
use crate::polynomial_error;
use crate::reading::lambda_of;

/// Which roots the result holds.
pub(crate) enum Selection {
    All,
    Real,
    Index(usize),
}

pub(crate) fn record(
    ctx: &Ctx<'_>,
    operation: &str,
    inputs: &[Value],
    output: &Value,
    polynomial: &IntegerPolynomial,
    selection: Selection,
) -> Result<(), Error> {
    if !ctx.recording() {
        return Ok(());
    }
    let (Some(operation), Some(kind)) = (
        ctx.operation(operation),
        ctx.registry().certificate_kind("root_isolation"),
    ) else {
        return Ok(());
    };
    let [Value::Expr(input), Value::Expr(variable), ..] = inputs else {
        return Ok(());
    };
    let (mut payload, cites) = payload(ctx, output, polynomial, selection)?;
    payload.extend([*input, *variable]);
    let claim = ctx.claim_call(BuiltinFunction::Tuple, &payload)?;
    ctx.record(|| Step {
        operation,
        inputs: inputs.to_vec(),
        output: output.clone(),
        rule: None,
        certificate: Some(Certificate {
            kind,
            claim,
            payload,
            cites,
        }),
    });
    Ok(())
}

fn payload(
    ctx: &Ctx<'_>,
    output: &Value,
    polynomial: &IntegerPolynomial,
    selection: Selection,
) -> Result<(Vec<Expr>, Vec<RuleTheorem>), Error> {
    let small = |value: i64| ctx.integer(Integer::from_i64(value));
    let selection = match selection {
        Selection::All => small(-1)?,
        Selection::Real => small(-2)?,
        Selection::Index(index) => small(index as i64)?,
    };
    let values: Vec<Expr> = match output {
        Value::Expr(value) => vec![*value],
        Value::List(values) => values
            .iter()
            .filter_map(|value| match value {
                Value::Expr(value) => Some(*value),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    };
    let factorization = polynomial.factor(ctx.run()).map_err(polynomial_error)?;
    let mut order = ordered_roots(ctx, &factorization.factors)?;
    separate(&factorization.factors, &mut order.distinct, ctx)?;
    let mut entries = Vec::with_capacity(order.distinct.len());
    let mut boxes: Vec<Vec<Option<Expr>>> = factorization
        .factors
        .iter()
        .map(|(factor, _)| vec![None; factor.degree().unwrap_or(0)])
        .collect();
    // The checker validates every factor box, not just the selection.
    let mut real = false;
    let mut complex = false;
    for (factor, index, location) in &order.distinct {
        match location {
            RootLocation::Real(_) => real = true,
            RootLocation::Complex(_) => complex = true,
        }
        let pair = [small(*factor as i64)?, small(*index as i64)?];
        entries.push(ctx.claim_call(BuiltinFunction::Tuple, &pair)?);
        boxes[*factor][*index] = Some(encode(ctx, location)?);
    }
    let mut payload = vec![
        lambda_of(ctx, polynomial)?,
        selection,
        ctx.claim_call(BuiltinFunction::Tuple, &values)?,
        ctx.claim_call(BuiltinFunction::Tuple, &entries)?,
    ];
    for ((factor, multiplicity), boxes) in factorization.factors.iter().zip(boxes) {
        let mut parts = vec![lambda_of(ctx, factor)?, small(*multiplicity as i64)?];
        parts.extend(boxes.into_iter().flatten());
        payload.push(ctx.claim_call(BuiltinFunction::Tuple, &parts)?);
    }
    let mut cites = Vec::new();
    if order.distinct.windows(2).any(|pair| matches!((&pair[0].2, &pair[1].2),
        (RootLocation::Complex(a),RootLocation::Complex(b)) if a.imaginary_lower > Rational::ZERO && a.real_upper > b.real_lower)) {
        cites.push(RuleTheorem("Verin.Rules.conjugatePairSum".into()));
        cites.push(RuleTheorem("Verin.Rules.equalRealPartOrder".into()));
    }
    if complex {
        cites.push(RuleTheorem(
            "Verin.Rules.complexRootIsolationCertificate".into(),
        ));
        cites.push(RuleTheorem("Verin.Rules.rectangleRootCount".into()));
    }
    if real {
        cites.push(RuleTheorem(
            "Verin.Rules.realRootIsolationCertificate".into(),
        ));
        cites.push(RuleTheorem("Verin.Rules.sturmVariations".into()));
    }
    Ok((payload, cites))
}

/// Boxes from which the checker can read the order: consecutive roots
/// refined until their real ranges separate (except ties of equal real
/// parts), then each conjugate pair given mirror-image boxes (the
/// intersection of the two, which still isolates the root).
fn separate(
    factors: &[(IntegerPolynomial, usize)],
    distinct: &mut [(usize, usize, RootLocation)],
    ctx: &Ctx<'_>,
) -> Result<(), Error> {
    let run = ctx.run();
    for position in 1..distinct.len() {
        let (left, right) = distinct.split_at_mut(position);
        let (first, second) = (&mut left[position - 1], &mut right[0]);
        let (RootLocation::Complex(a), RootLocation::Complex(b)) = (&first.2, &second.2) else {
            continue;
        };
        // Conjugate pairs come back unrefined (`compare_roots` knows them).
        let overlapping = a.real_lower < b.real_upper && b.real_lower < a.real_upper;
        // Across factors the pair sort already separated adjacent boxes.
        if overlapping && first.0 == second.0 {
            compare_roots(
                &factors[first.0].0,
                &mut first.2,
                &factors[second.0].0,
                &mut second.2,
                run,
            )
            .map_err(polynomial_error)?;
        }
    }
    // Each factor's complex roots come in (lower, upper) conjugate pairs.
    let mut by_root: IdMap<(usize, usize), usize> = IdMap::default();
    for (position, (factor, index, _)) in distinct.iter().enumerate() {
        by_root.insert((*factor, *index), position);
    }
    let lower_boxes: Vec<(usize, usize, ComplexBox)> = distinct
        .iter()
        .filter_map(|(factor, index, location)| match location {
            RootLocation::Complex(area) if area.imaginary_upper < Rational::ZERO => {
                Some((*factor, *index, area.clone()))
            }
            _ => None,
        })
        .collect();
    for (factor, index, lower) in lower_boxes {
        let Some(&upper_position) = by_root.get(&(factor, index + 1)) else {
            continue;
        };
        let RootLocation::Complex(upper) = &distinct[upper_position].2 else {
            continue;
        };
        let mirrored = lower.conjugate();
        let common = ComplexBox {
            real_lower: upper.real_lower.clone().max(mirrored.real_lower),
            real_upper: upper.real_upper.clone().min(mirrored.real_upper),
            imaginary_lower: upper.imaginary_lower.clone().max(mirrored.imaginary_lower),
            imaginary_upper: upper.imaginary_upper.clone().min(mirrored.imaginary_upper),
        };
        distinct[by_root[&(factor, index)]].2 = RootLocation::Complex(common.conjugate());
        distinct[upper_position].2 = RootLocation::Complex(common);
    }
    Ok(())
}

fn encode(ctx: &Ctx<'_>, location: &RootLocation) -> Result<Expr, Error> {
    let number = |value: &Rational| ctx.rational(value.clone());
    let parts = match location {
        RootLocation::Real(interval) => vec![number(&interval.lower)?, number(&interval.upper)?],
        RootLocation::Complex(area) => vec![
            number(&area.real_lower)?,
            number(&area.real_upper)?,
            number(&area.imaginary_lower)?,
            number(&area.imaginary_upper)?,
        ],
    };
    ctx.claim_call(BuiltinFunction::Tuple, &parts)
}
