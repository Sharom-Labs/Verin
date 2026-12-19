//! Exact determinant comparisons without materialising the deferred result.
//! A zero modular image alone never proves singularity.
use super::{DET, explicit, get};
use crate::{
    exact::modular::{self, ModularMatrix},
    matrix::read_dense,
};
use std::cmp::Ordering;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational, Value};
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
        let equality = function == F::Equal.id() || function == F::NotEqual.id();
        let order = match ctx.view(right)? {
            NodeView::Integer(target) => match compare_integer(ctx, base, target, equality)? {
                Some(order) => Some(order),
                None => compare_rational(ctx, base, &Rational::from_integer(target.clone()))?,
            },
            NodeView::Rational(target) => compare_rational(ctx, base, target)?,
            _ => None,
        };
        let Some(order) = order else {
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
fn compare_integer(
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

/// Over the rationals the integer magnitude shortcut is invalid: a later
/// diagonal factor can have magnitude below one. Multiply the whole diagonal.
fn compare_rational(
    ctx: &Ctx<'_>,
    base: Expr,
    target: &Rational,
) -> Result<Option<Ordering>, Error> {
    // Strict entry-ring matrices have different arithmetic and are handled by
    // their own ordinary determinant operation, not by this real comparison.
    if !explicit(ctx, base)? {
        return Ok(None);
    }
    let matrix = read_dense(ctx, "determinant", base)?;
    let n = matrix.rows;
    let one = Rational::from_integer(Integer::ONE);
    let zero = Rational::from_integer(Integer::ZERO);
    if n == 0 {
        return Ok(Some(one.cmp(target)));
    }
    let mut entries = Vec::with_capacity(matrix.entries.len());
    let mut upper = true;
    let mut lower = true;
    for (i, entry) in matrix.entries.into_iter().enumerate() {
        ctx.check()?;
        let q = match ctx.view(entry)? {
            NodeView::Integer(n) => Rational::from_integer(n.clone()),
            NodeView::Rational(q) => q.clone(),
            _ => return Ok(None),
        };
        if !q.is_zero() {
            upper &= i / n <= i % n;
            lower &= i / n >= i % n;
        }
        entries.push(q);
    }
    if upper || lower {
        let mut det = one;
        for i in 0..n {
            det = det.multiply(&entries[i * (n + 1)], ctx.run())?;
        }
        return Ok(Some(det.cmp(target)));
    }
    if n <= 16
        && entries.chunks_exact(n).enumerate().any(|(i, row)| {
            row.iter().all(Rational::is_zero)
                || entries[..i * n]
                    .chunks_exact(n)
                    .any(|earlier| row == earlier)
        })
    {
        // A zero row, or the difference of two identical rows, is a
        // nonzero vector in the left kernel.
        return Ok(Some(zero.cmp(target)));
    }
    if n > 16 || !(0..n).all(|i| (0..i).all(|j| entries[i * n + j] == entries[j * n + i])) {
        return Ok(None);
    }
    // For symmetric A, positive pivots of A or -A prove definiteness by
    // successive congruences. Only use the sign when it separates target.
    let negative = entries[0].signum() < 0;
    let sign = if negative && n % 2 == 1 { -1 } else { 1 };
    if target.signum() == sign {
        return Ok(None);
    }
    if negative {
        for q in &mut entries {
            *q = q.negate();
        }
    }
    for k in 0..n {
        ctx.check()?;
        let pivot = entries[k * n + k].clone();
        if pivot.signum() <= 0 {
            return Ok(None);
        }
        for i in k + 1..n {
            let multiplier = entries[i * n + k].divide(&pivot, ctx.run())?;
            for j in k + 1..=i {
                let product = multiplier.multiply(&entries[j * n + k], ctx.run())?;
                entries[i * n + j] = entries[i * n + j].subtract(&product, ctx.run())?;
            }
        }
    }
    Ok(Some(sign.cmp(&target.signum())))
}
