//! The conditions of a solution without those that the others imply.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr};

use crate::build;

/// Conditions equivalent to `conditions` where the `formulas` have values.
pub(super) fn shortened(
    ctx: &Ctx<'_>,
    conditions: &[Expr],
    formulas: &[Expr],
) -> Result<Vec<Expr>, Error> {
    let mut plain = Vec::new();
    for &condition in conditions {
        match build::arguments_of(ctx, condition, F::NotEqual)? {
            Some(&[e, zero]) if build::is_zero(ctx, zero)? => {
                let mut parts = Vec::new();
                build::split_product(ctx, e, &mut parts)?;
                for part in parts {
                    let part = build::nonzero(ctx, part)?;
                    build::add_condition(ctx, &mut plain, part)?;
                }
            }
            _ => build::add_condition(ctx, &mut plain, condition)?,
        }
    }
    let mut kept: Vec<Expr> = Vec::new();
    for (index, &condition) in plain.iter().enumerate() {
        let others: Vec<Expr> = kept
            .iter()
            .chain(&plain[index + 1..])
            .copied()
            .collect();
        if !is_implied(ctx, condition, &others, formulas)? {
            kept.push(condition);
        }
    }
    Ok(kept)
}

fn is_implied(
    ctx: &Ctx<'_>,
    condition: Expr,
    others: &[Expr],
    formulas: &[Expr],
) -> Result<bool, Error> {
    // A strict bound implies the weak one and that the value isn't zero.
    for (weak, strict) in [
        (F::GreaterOrEqual, F::Greater),
        (F::LessOrEqual, F::Less),
        (F::NotEqual, F::Greater),
        (F::NotEqual, F::Less),
    ] {
        if let Some(&[a, b]) = build::arguments_of(ctx, condition, weak)?
            && others.contains(&ctx.construct_builtin(strict, &[a, b])?)
        {
            return Ok(true);
        }
    }
    // True wherever it has a value, and it has one wherever the formulas
    // and the other conditions have.
    if !matches!(
        build::decide(ctx, condition)?,
        verin_rewriting::Decision::WhereDefined(true)
    ) {
        return Ok(false);
    }
    let Some(sides) = relation_sides(ctx, condition)? else {
        return Ok(false);
    };
    let mut defined = formulas.to_vec();
    if let Some(&first) = formulas.first() {
        defined.push(ctx.guarded(first, others)?);
    }
    verin_core_functions::defined_with(ctx, &sides, &defined)
}

/// What a relation, or its negation, compares.
fn relation_sides(ctx: &Ctx<'_>, condition: Expr) -> Result<Option<Vec<Expr>>, Error> {
    if let Some(&[inner]) = build::arguments_of(ctx, condition, F::Not)? {
        return relation_sides(ctx, inner);
    }
    for relation in [
        F::Equal,
        F::NotEqual,
        F::Greater,
        F::GreaterOrEqual,
        F::Less,
        F::LessOrEqual,
        F::Element,
    ] {
        if let Some(sides) = build::arguments_of(ctx, condition, relation)? {
            return Ok(Some(sides.to_vec()));
        }
    }
    Ok(None)
}
