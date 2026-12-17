//! Real basis for the Laurent monomial z=exp(iu) or exp(u).
use super::*;
use cedar_kernel::FunctionId;
pub(super) fn head(ctx: &Ctx<'_>, f: FunctionId) -> Option<(bool, bool)> {
    if f == B::Sin.id() {
        Some((true, false))
    } else if f == B::Cos.id() {
        Some((false, false))
    } else if Some(f) == ctx.registry().function("sinh") {
        Some((true, true))
    } else if Some(f) == ctx.registry().function("cosh") {
        Some((false, true))
    } else {
        None
    }
}

/// In the paired Laurent basis S=(z-z⁻¹)/(2j), C=(z+z⁻¹)/2,
/// j²=sign, we have S'=C, C'=sign S and C²-sign S²=1.
/// Never introduce a half-angle pole at odd multiples of pi.
struct Wave<'a, 'c, 'w> {
    b: &'a Builder<'c, 'w>,
    s: Expr,
    c: Expr,
    sign: i64,
    real: bool,
}
impl Wave<'_, '_, '_> {
    fn product(&self, m: i64, n: i64) -> Result<Expr, Error> {
        let b = self.b;
        let mut factors = vec![];
        for (v, k) in [(self.s, m), (self.c, n)] {
            if k != 0 {
                factors.push(b.ctx.power(v, b.integer(k)?)?);
            }
        }
        b.multiply(&factors)
    }
    /// Reduce S^m C^n by differentiating S^(m±1) C^(n±1).
    /// Move negative powers toward zero first, then positive powers.
    fn integral(&self, mut m: i64, mut n: i64, u: Expr) -> Result<Expr, Error> {
        let b = self.b;
        let j = self.sign;
        let mut terms = vec![];
        let mut scale = b.integer(1)?;
        while m.abs() > 1 || n.abs() > 1 {
            let (a, d, k, next_m, next_n) = if m < -1 {
                (
                    self.product(m + 1, n + 1)?,
                    m + 1,
                    -j * (m + n + 2),
                    m + 2,
                    n,
                )
            } else if n < -1 {
                (self.product(m + 1, n + 1)?, -n - 1, -(m + n + 2), m, n + 2)
            } else if m > 1 {
                (self.product(m - 1, n + 1)?, j * (m + n), 1 - m, m - 2, n)
            } else {
                (self.product(m + 1, n - 1)?, m + n, n - 1, m, n - 2)
            };
            scale = b.divide(scale, b.integer(d)?)?;
            terms.push(b.multiply(&[scale, a])?);
            if k == 0 {
                return b.add(&terms);
            }
            scale = b.multiply(&[scale, b.integer(k)?])?;
            (m, n) = (next_m, next_n);
        }
        let log = |a| b.logarithm(a, self.real);
        let base = match (m, n) {
            (0, 0) => u,
            (0, 1) => self.s,
            (1, 0) => b.multiply(&[b.integer(j)?, self.c])?,
            (1, 1) => b.divide(self.product(2, 0)?, b.integer(2)?)?,
            (1, -1) => b.multiply(&[b.integer(j)?, log(self.c)?])?,
            (-1, 1) => log(self.s)?,
            (-1, -1) => log(self.product(1, -1)?)?,
            (-1, 0) => log(b.divide(self.s, b.add(&[b.integer(1)?, self.c])?)?)?,
            (0, -1) if j == 1 => b.function("arctan", self.s)?,
            (0, -1) => log(b.divide(b.add(&[b.integer(1)?, self.s])?, self.c)?)?,
            _ => unreachable!(),
        };
        terms.push(b.multiply(&[scale, base])?);
        b.add(&terms)
    }
}

pub(super) fn integrate(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    let mut stack = vec![e];
    let mut seen = std::collections::HashSet::new();
    let mut wave = None;
    let mut tan = None;
    while let Some(v) = stack.pop() {
        if !seen.insert(v) {
            continue;
        }
        match ctx.view(v)? {
            NodeView::Integer(_) | NodeView::Rational(_) => continue,
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                stack.extend_from_slice(arguments)
            }
            NodeView::Call {
                function,
                arguments: &[a, n],
            } if function == B::Power.id()
                && reading::integer_exponent(ctx, n)?.is_some_and(|n| n.abs() <= 64) =>
            {
                stack.push(a)
            }
            NodeView::Call {
                function,
                arguments: &[u],
            } => {
                let hyper = if let Some((_, h)) = head(ctx, function) {
                    h
                } else if function == B::Tan.id()
                    || Some(function) == ctx.registry().function("tanh")
                {
                    tan = Some(v);
                    function != B::Tan.id()
                } else {
                    return Ok(None);
                };
                if wave.replace((u, hyper)).is_some_and(|w| w != (u, hyper)) {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
    let Some((u, hyper)) = wave else {
        return Ok(None);
    };
    let Some(du) = derivative(b, u)? else {
        return Ok(None);
    };
    if !matches!(ctx.view(du)?, NodeView::Integer(_) | NodeView::Rational(_))
        || du == b.integer(0)?
    {
        return Ok(None);
    }
    let s = b.function(if hyper { "sinh" } else { "sin" }, u)?;
    let c = b.function(if hyper { "cosh" } else { "cos" }, u)?;
    let e = if let Some(t) = tan {
        cedar_rewriting::substitute_exact(ctx, e, &[(t, b.divide(s, c)?)])?
    } else {
        e
    };
    let e = match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    };
    let mut params = [s, c];
    params.sort_by(|a, b| ctx.compare(*a, *b));
    let i = usize::from(params[0] != s);
    let k = K::new(ctx, 2);
    let f = reading::read(&k, &Dependence::new(x), &params, e)?;
    let r = k.divide(
        &f.numerator.coefficient(&k, 0),
        &f.denominator.coefficient(&k, 0),
    )?;
    let [(den, d)] = r.denominator.terms() else {
        return Ok(None);
    };
    let real = b.real
        && ctx
            .facts(u)?
            .domain
            .standard
            .contains(cedar_kernel::StandardDomain::REALS);
    let w = Wave {
        b,
        s,
        c,
        sign: if hyper { 1 } else { -1 },
        real,
    };
    let mut terms = vec![];
    for (power, a) in r.numerator.terms() {
        let n =
            |index: usize| i64::from(power.exponents()[index]) - i64::from(den.exponents()[index]);
        if n(0).abs() + n(1).abs() > 128 {
            return Ok(None);
        }
        let v = w.integral(n(i), n(1 - i), u)?;
        terms.push(b.multiply(&[ctx.integer(a.clone())?, v])?);
    }
    b.divide(b.add(&terms)?, b.multiply(&[ctx.integer(d.clone())?, du])?)
        .map(Some)
}
