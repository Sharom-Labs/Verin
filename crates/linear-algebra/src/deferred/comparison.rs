//! Exact enclosures and modular exclusions for integer determinants. No
//! conclusion about singularity follows from a zero modular image alone.
use super::{DET, explicit, get};
use crate::{
    exact::modular::{self, ModularMatrix},
    matrix::read_dense,
};
use std::cmp::Ordering;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Value};
use verin_number_theory::{Modulus, remainder_u64};

pub(super) fn decision(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [Value::Expr(c)] = args else {
        return Ok(Value::Nothing);
    };
    let NodeView::Call {
        function,
        arguments: [a, b],
    } = ctx.view(*c)?
    else {
        return Ok(Value::Nothing);
    };
    for (left, right, reversed) in [(*a, *b, false), (*b, *a, true)] {
        let Some(base) = get(ctx, left, DET)? else {
            continue;
        };
        let NodeView::Integer(target) = ctx.view(right)? else {
            continue;
        };
        let equality = function == F::Equal.id() || function == F::NotEqual.id();
        let Some(order) = compare(ctx, base, target, equality)? else {
            continue;
        };
        let order = if reversed { order.reverse() } else { order };
        let Some((_, yes)) = [
            (F::Equal, order.is_eq()),
            (F::NotEqual, !order.is_eq()),
            (F::Less, order.is_lt()),
            (F::LessOrEqual, order.is_le()),
            (F::Greater, order.is_gt()),
            (F::GreaterOrEqual, order.is_ge()),
        ]
        .into_iter()
        .find(|(f, _)| f.id() == function) else {
            continue;
        };
        return Ok(Value::Expr(
            ctx.construct_builtin(if yes { F::True } else { F::False }, &[])?,
        ));
    }
    Ok(Value::Nothing)
}

// In equality-only mode either non-equal ordering represents exclusion.
fn compare(
    ctx: &Ctx<'_>,
    base: Expr,
    target: &Integer,
    equality: bool,
) -> Result<Option<Ordering>, Error> {
    if !explicit(ctx, base)? {
        return Ok(None);
    }
    let m = read_dense(ctx, "determinant", base)?;
    let n = m.rows;
    if n == 0 {
        return Ok(Some(Integer::ONE.cmp(target)));
    }
    let mut entries = Vec::with_capacity(m.entries.len());
    for e in m.entries {
        let NodeView::Integer(v) = ctx.view(e)? else {
            return Ok(None);
        };
        entries.push(v.clone())
    }
    let mut dominant = true;
    let mut negative = false;
    let mut upper = Integer::ONE;
    for (i, row) in entries.chunks_exact(n).enumerate() {
        ctx.check()?;
        let mut radius = Integer::ZERO;
        for (j, v) in row.iter().enumerate() {
            if j != i {
                radius = radius.add(&v.abs())
            }
        }
        let diag = row[i].abs();
        dominant &= diag > radius;
        negative ^= row[i].is_negative();
        let norm = diag.add(&radius);
        // A zero row gives an explicit left kernel vector.
        if norm.is_zero() {
            return Ok(Some(Integer::ZERO.cmp(target)));
        }
        if upper <= target.abs() {
            upper = upper.multiply(&norm, ctx.run())?
        }
    }
    let mut upper_triangular = true;
    let mut lower_triangular = true;
    for (i, row) in entries.chunks_exact(n).enumerate() {
        upper_triangular &= row[..i].iter().all(Integer::is_zero);
        lower_triangular &= row[i + 1..].iter().all(Integer::is_zero);
        if !upper_triangular && !lower_triangular {
            break;
        }
    }
    if upper_triangular || lower_triangular {
        let diagonal = (0..n).map(|i| &entries[i * (n + 1)]);
        if diagonal.clone().any(Integer::is_zero) {
            return Ok(Some(Integer::ZERO.cmp(target)));
        }
        // Bound the multiplication by the target's magnitude. Once beyond
        // it, any remaining nonzero integer factors can only keep it there.
        let mut magnitude = Integer::ONE;
        let target_magnitude = target.abs();
        for entry in diagonal {
            if magnitude > target_magnitude {
                break;
            }
            magnitude = magnitude.multiply(&entry.abs(), ctx.run())?;
        }
        let order = if negative != target.is_negative() {
            if negative {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        } else if negative {
            target_magnitude.cmp(&magnitude)
        } else {
            magnitude.cmp(&target_magnitude)
        };
        return Ok(Some(order));
    }
    // Hadamard and ||row||₂ ≤ ||row||₁. For strict diagonal dominance
    // scaling every off-diagonal entry continuously to zero preserves rank.
    if target.abs() > upper {
        return Ok(Some(Integer::ZERO.cmp(target)));
    }
    if dominant && (target.is_zero() || negative != target.is_negative()) {
        return Ok(Some(if negative {
            Ordering::Less
        } else {
            Ordering::Greater
        }));
    }
    if equality
        && n <= 128
        && let Some(p) = Modulus::new(65537)
    {
        let image = ModularMatrix::reduce(n, n, &entries, &p);
        if modular::reduce(&image, &p).determinant != remainder_u64(target, 65537) {
            return Ok(Some(Ordering::Less));
        }
    }
    Ok(None)
}
