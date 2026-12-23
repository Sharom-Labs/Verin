//! Both approved call forms construct the same head; an omitted a is one.

use verin_kernel::{
    Construction, Ctx, Error, ErrorKind, Expr, FactBits, Integer, NodeView, Rational, RuleOutcome,
    Value,
};

fn invalid() -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "arguments".into(),
        },
        "zeta_function takes an expression s and an optional expression a",
    )
}

pub(super) fn operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let args = match args {
        [s, Value::Nothing] => std::slice::from_ref(s),
        [_] | [_, _] => args,
        _ => return Err(invalid()),
    };
    super::construct_notation(ctx, "zeta_function", args.len(), args)
}

pub(super) fn construct(c: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = c.ctx();
    let args = c.arguments();
    let int = |n| ctx.integer(Integer::from_i64(n));
    match *args {
        [s] => {
            let NodeView::Integer(n) = ctx.view(s)? else {
                return Ok(RuleOutcome::Keep);
            };
            if n.is_negative()
                && n.divide_floor(&Integer::from_i64(2), ctx.run())?
                    .1
                    .is_zero()
            {
                c.cite("Verin.Rules.zetaTrivialZero");
                return Ok(RuleOutcome::Replace(int(0)?));
            }
            let Some(n) = n.to_i64().filter(|n| (-63..=64).contains(n)) else {
                return Ok(RuleOutcome::Keep);
            };
            if n <= 0 {
                c.cite("Verin.Rules.zetaNonpositiveInteger");
                return Ok(RuleOutcome::Replace(bernoulli_value(ctx, n, int(1)?)?));
            }
            if n % 2 == 0 {
                let bernoulli = ctx
                    .registry()
                    .function("bernoulli_polynomial")
                    .expect("registered Bernoulli polynomial");
                let value = ctx.construct(bernoulli, &[int(0)?, s])?;
                let mut factorial = Integer::ONE;
                for k in 2..=n {
                    factorial = factorial.multiply(&Integer::from_i64(k), ctx.run())?;
                }
                let sign = if n % 4 == 0 { -1 } else { 1 };
                let coef = Rational::new(
                    Integer::from_i128(i128::from(sign) << (n - 1)),
                    factorial,
                    ctx.run(),
                )?;
                let pi = ctx.registry().function("pi").expect("registered pi");
                let powers = ctx.power(ctx.construct(pi, &[])?, s)?;
                c.cite("Verin.Rules.zetaPositiveEven");
                return Ok(RuleOutcome::Replace(
                    ctx.multiply(ctx.multiply(ctx.rational(coef)?, value)?, powers)?,
                ));
            }
            Ok(RuleOutcome::Keep)
        }
        [s, a] => {
            if matches!(ctx.view(a)?, NodeView::Integer(n) if *n == Integer::ONE) {
                return Ok(RuleOutcome::Replace(ctx.construct(c.function(), &[s])?));
            }
            if ctx.facts(a)?.bits.contains(FactBits::POSITIVE)
                && matches!(ctx.view(s)?, NodeView::Integer(n) if n.is_zero())
            {
                let half = ctx.rational(Rational::from_i128_ratio(1, 2)?)?;
                c.cite("Verin.Rules.hurwitzZetaZeroOrder");
                return Ok(RuleOutcome::Replace(
                    ctx.add(half, ctx.multiply(int(-1)?, a)?)?,
                ));
            }
            let NodeView::Integer(n) = ctx.view(s)? else {
                return Ok(RuleOutcome::Keep);
            };
            let Some(n) = n.to_i64().filter(|n| (-63..=0).contains(n)) else {
                return Ok(RuleOutcome::Keep);
            };
            let af = ctx.facts(a)?;
            if !af.is_finite_scalar() {
                return Ok(RuleOutcome::Keep);
            }
            if !af.bits.contains(FactBits::POSITIVE) {
                let Some(re) = ctx.registry().function("real_part") else {
                    return Ok(RuleOutcome::Keep);
                };
                let re = ctx.facts(ctx.construct(re, &[a])?)?;
                if !re.is_finite_scalar() || !re.bits.contains(FactBits::POSITIVE) {
                    return Ok(RuleOutcome::Keep);
                }
            }
            Ok(RuleOutcome::Replace(bernoulli_value(ctx, n, a)?))
        }
        _ => Err(invalid()),
    }
}

/// At integer s≤0 the Euler–Maclaurin continuation terminates and gives
/// ζ(s,a) = −B_(1−s)(a)/(1−s). The caller checks the Hurwitz shift domain.
fn bernoulli_value(ctx: &Ctx<'_>, n: i64, a: Expr) -> Result<Expr, Error> {
    let bernoulli = ctx
        .registry()
        .function("bernoulli_polynomial")
        .expect("registered Bernoulli polynomial");
    let degree = 1 - n;
    let value = ctx.construct(bernoulli, &[a, ctx.integer(Integer::from_i64(degree))?])?;
    let scale = ctx.rational(Rational::from_i128_ratio(-1, i128::from(degree))?)?;
    ctx.multiply(scale, value)
}
