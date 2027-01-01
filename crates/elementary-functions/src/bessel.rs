//! Exact cylindrical Bessel connections and Airy origin values.

use verin_kernel::{
    BuiltinFunction as B, Construction, Ctx, Error, Expr, FactBits, Integer, NodeView, Rational,
    RegistrationError, RegistryBuilder, RuleOutcome,
};

pub(super) fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    builder.function(super::descriptor("bessel_j", 2, Some(construct), None))?;
    Ok(())
}

fn construct(step: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = step.ctx();
    let &[order, arg] = step.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if let NodeView::Integer(n) = ctx.view(order)?
        && matches!(ctx.view(arg)?, NodeView::Integer(x) if x.signum() == 0)
    {
        step.cite("Verin.Rules.besselJAtZero");
        return Ok(RuleOutcome::Replace(ctx.integer(if n.signum() == 0 {
            Integer::ONE
        } else {
            Integer::ZERO
        })?));
    }
    Ok(RuleOutcome::Keep)
}

/// Preserve the exact normalization, not a rounded enclosure, at the origin.
pub(super) fn airy_origin(c: &mut Construction<'_, '_>, bi: bool) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    if !matches!(ctx.view(x)?, NodeView::Integer(n) if n.is_zero()) {
        return Ok(RuleOutcome::Keep);
    }
    let fraction = |n, d| ctx.rational(verin_kernel::Rational::from_i128_ratio(n, d)?);
    let f = ctx
        .registry()
        .function("gamma_function")
        .expect("registered gamma");
    let three = ctx.integer(Integer::from_i64(3))?;
    let two_thirds = fraction(2, 3)?;
    let denominator = ctx.multiply(
        ctx.power(three, two_thirds)?,
        ctx.construct(f, &[two_thirds])?,
    )?;
    let mut value = ctx.power(denominator, ctx.integer(Integer::from_i64(-1))?)?;
    if bi {
        value = ctx.multiply(ctx.power(three, fraction(1, 2)?)?, value)?;
    }
    c.cite(if bi {
        "Verin.Rules.airyBiZero"
    } else {
        "Verin.Rules.airyAiZero"
    });
    Ok(RuleOutcome::Replace(value))
}

/// The approved cylindrical J head shares the legacy normalization at zero.
pub(super) fn cylindrical_j(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x, order] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Integer(n) = ctx.view(order)? else {
        return cylindrical_half(c, HalfFamily::J);
    };
    if matches!(ctx.view(x)?, NodeView::Integer(x) if x.is_zero()) {
        let value = ctx.integer(if n.is_zero() {
            Integer::ONE
        } else {
            Integer::ZERO
        })?;
        c.cite("Verin.Rules.besselJAtZero");
        return Ok(RuleOutcome::Replace(value));
    }
    if n.is_negative() {
        let odd = !n
            .divide_floor(&Integer::from_i64(2), ctx.run())?
            .1
            .is_zero();
        let positive = ctx.integer(n.negate())?;
        let mut value = ctx.construct(c.function(), &[x, positive])?;
        if odd {
            value = ctx.multiply(ctx.integer(Integer::from_i64(-1))?, value)?;
        }
        c.cite("Verin.Rules.besselJNegativeOrder");
        return Ok(RuleOutcome::Replace(value));
    }
    Ok(RuleOutcome::Keep)
}

#[derive(Clone, Copy)]
pub(super) enum HalfFamily {
    J,
    Y,
    I,
    K,
}

/// Exact bounded half-order reductions on the certified positive real axis. For an
/// undecided argument keep the principal head, rather than transferring
/// its slit or origin exclusions to a totalized elementary expression.
pub(super) fn cylindrical_half(
    c: &mut Construction<'_, '_>,
    family: HalfFamily,
) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let &[x, order] = c.arguments() else {
        return Ok(RuleOutcome::Keep);
    };
    let NodeView::Rational(order) = ctx.view(order)? else {
        return Ok(RuleOutcome::Keep);
    };
    let Some(mut twice_order) = order
        .numerator()
        .to_i64()
        .filter(|n| n.unsigned_abs() <= 33)
    else {
        return Ok(RuleOutcome::Keep);
    };
    let facts = ctx.facts(x)?;
    if order.denominator().to_i64() != Some(2) || !facts.bits.contains(FactBits::POSITIVE) {
        return Ok(RuleOutcome::Keep);
    }
    // At infinity the closed forms of J, Y, and I are undefined products
    // (`sin(∞)`, `∞·0`), though the functions have limits there.
    if !matches!(family, HalfFamily::K) && !facts.is_finite_scalar() {
        return Ok(RuleOutcome::Keep);
    }
    let int = |n| ctx.integer(Integer::from_i64(n));
    let unary = |name: &str| {
        let id = ctx
            .registry()
            .function(name)
            .expect("registered elementary function");
        ctx.construct(id, &[x])
    };
    let minus = int(-1)?;
    if matches!(family, HalfFamily::K) {
        twice_order = twice_order.abs();
    }
    let base = |sign| -> Result<_, Error> {
        Ok(match (family, sign) {
            (HalfFamily::J, -1) => ctx.construct_builtin(B::Cos, &[x])?,
            (HalfFamily::J, _) | (HalfFamily::Y, -1) => ctx.construct_builtin(B::Sin, &[x])?,
            (HalfFamily::Y, _) => ctx.multiply(minus, ctx.construct_builtin(B::Cos, &[x])?)?,
            (HalfFamily::I, -1) => unary("cosh")?,
            (HalfFamily::I, _) => unary("sinh")?,
            (HalfFamily::K, _) => ctx.construct_builtin(B::Exp, &[ctx.multiply(minus, x)?])?,
        })
    };
    // Walk away from zero; the signed order matters for J and Y. The
    // I recurrence changes direction and sign together, and K is even
    // in order, so their updates do not depend on the direction.
    let direction = twice_order.signum();
    let negative = matches!(family, HalfFamily::Y) && twice_order == 1;
    // In the base Y_(1/2), carry the minus sign into the final product
    // rather than constructing and flattening a separate negated cosine.
    let mut value = if negative {
        ctx.construct_builtin(B::Cos, &[x])?
    } else {
        base(direction)?
    };
    if twice_order.unsigned_abs() > 1 {
        let mut adjacent = base(-direction)?;
        let inverse = ctx.power(x, minus)?;
        for k in 0..(twice_order.abs() - 1) / 2 {
            ctx.check()?;
            let weight = ctx.multiply(int(2 * k + 1)?, inverse)?;
            let multiple = ctx.multiply(weight, value)?;
            let next = match family {
                HalfFamily::J | HalfFamily::Y => {
                    let signed = if direction < 0 {
                        ctx.multiply(minus, multiple)?
                    } else {
                        multiple
                    };
                    ctx.add(signed, ctx.multiply(minus, adjacent)?)?
                }
                HalfFamily::I => ctx.add(adjacent, ctx.multiply(minus, multiple)?)?,
                HalfFamily::K => ctx.add(adjacent, multiple)?,
            };
            adjacent = value;
            value = next;
        }
    }
    Ok(RuleOutcome::Replace(apply_half_normalizer(
        ctx,
        x,
        matches!(family, HalfFamily::K),
        negative,
        value,
    )?))
}

fn apply_half_normalizer(
    ctx: &Ctx<'_>,
    x: Expr,
    k: bool,
    negative: bool,
    value: Expr,
) -> Result<Expr, Error> {
    let int = |n| ctx.integer(Integer::from_i64(n));
    let pi = ctx.construct(ctx.registry().function("pi").expect("registered pi"), &[])?;
    let apply = |factor| {
        if negative {
            ctx.construct_builtin(B::Multiply, &[int(-1)?, factor, value])
        } else {
            ctx.multiply(factor, value)
        }
    };
    if let Some(q) = crate::facts::number(ctx, x)?
        && let (Some(n), Some(d)) = (q.numerator().to_i64(), q.denominator().to_i64())
    {
        // x is already proved positive: sqrt(r*pi^s) = sqrt(r)*pi^(s/2).
        // Fold the rational scale before constructing symbolic powers.
        let (n, d) = (i128::from(n), i128::from(d));
        let r = if k {
            Rational::from_i128_ratio(d, 2 * n)?
        } else {
            Rational::from_i128_ratio(2 * d, n)?
        };
        let exact_root = |i: &Integer| {
            let i = u128::try_from(i.to_i128()?).ok()?;
            let root = i.isqrt();
            (root * root == i).then_some(root as i128)
        };
        if let (Some(p), Some(q)) = (exact_root(r.numerator()), exact_root(r.denominator())) {
            let exponent = ctx.rational(Rational::from_i128_ratio(if k { 1 } else { -1 }, 2)?)?;
            let root = ctx.power(pi, exponent)?;
            let p = if negative { -p } else { p };
            if p == q {
                return ctx.multiply(root, value);
            }
            let scale = ctx.rational(Rational::from_i128_ratio(p, q)?)?;
            return ctx.construct_builtin(B::Multiply, &[scale, root, value]);
        }
        let pi_factor = if k { pi } else { ctx.power(pi, int(-1)?)? };
        let radicand = ctx.multiply(ctx.rational(r)?, pi_factor)?;
        return apply(ctx.construct_builtin(B::Sqrt, &[radicand])?);
    }
    let two = int(2)?;
    let (numerator, denominator) = if k { (pi, two) } else { (two, pi) };
    let reciprocal = ctx.power(ctx.multiply(denominator, x)?, int(-1)?)?;
    apply(ctx.construct_builtin(B::Sqrt, &[ctx.multiply(numerator, reciprocal)?])?)
}
