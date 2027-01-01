//! Real basis for the Laurent monomial z=exp(iu) or exp(u).
use super::*;
use verin_kernel::{FunctionId, IdSet};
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
    /// A half-angle chart would jump on a regular real period. For
    /// k/(a+b C+c S) put D=a+b C+c S and T=b S-c C. When Δ²=a²-b²-c²
    /// is positive, choose Δ of the sign of a: D+Δ never crosses zero.
    /// The phase of 1+(b-ic)exp(iu)/(a+Δ) then has a single chart.
    fn periodic(&self, r: &F, i: usize, u: Expr, du: Expr) -> Result<Option<Expr>, Error> {
        if !self.real
            || self.sign != -1
            || r.numerator.total_degree() != Some(0)
            || r.denominator.total_degree() != Some(1)
        {
            return Ok(None);
        }
        let b = self.b;
        let ctx = b.ctx;
        let mut a = Integer::ZERO;
        let mut cosine = Integer::ZERO;
        let mut sine = Integer::ZERO;
        for (m, v) in r.denominator.terms() {
            if m.exponents()[i] == 1 {
                sine = v.clone()
            } else if m.exponents()[1 - i] == 1 {
                cosine = v.clone()
            } else {
                a = v.clone()
            }
        }
        let square = |v: &Integer| v.multiply(v, ctx.run());
        let delta = square(&a)?
            .subtract(&square(&cosine)?)
            .subtract(&square(&sine)?);
        if delta.is_negative() || a.is_zero() {
            return Ok(None);
        }
        let k = ctx.integer(r.numerator.terms()[0].1.clone())?;
        let d = b.add(&[
            ctx.integer(a.clone())?,
            b.multiply(&[ctx.integer(cosine.clone())?, self.c])?,
            b.multiply(&[ctx.integer(sine.clone())?, self.s])?,
        ])?;
        let t = b.add(&[
            b.multiply(&[ctx.integer(cosine)?, self.s])?,
            b.multiply(&[ctx.integer(sine.negate())?, self.c])?,
        ])?;
        if delta.is_zero() {
            return b
                .divide(b.multiply(&[k, t])?, b.multiply(&[ctx.integer(a)?, du, d])?)
                .map(Some);
        }
        let root = b.square_root(ctx.integer(delta)?)?;
        let root = if a.is_negative() {
            b.multiply(&[b.integer(-1)?, root])?
        } else {
            root
        };
        let angle = b.function("arctan", b.divide(t, b.add(&[d, root])?)?)?;
        let v = b.add(&[u, b.multiply(&[b.integer(-2)?, angle])?])?;
        b.divide(b.multiply(&[k, v])?, b.multiply(&[du, root])?)
            .map(Some)
    }

    /// General rational case: change coordinates on z=exp(j u), j²=σ,
    /// to y=(z−1)/(j(z+1)). S=2y/(1−σy²), C=(1+σy²)/(1−σy²),
    /// du=2dy/(1−σy²). All coefficients then lie in Q. Evaluate the
    /// result at S/(1+C) on real paths to keep the paired real form.
    fn rational(&self, e: Expr, u: Expr, du: Expr, rotation: usize) -> Result<Option<Expr>, Error> {
        let b = self.b;
        let ctx = b.ctx;
        let y = b.variable;
        let one = b.integer(1)?;
        let two = b.integer(2)?;
        let square = b.multiply(&[b.integer(self.sign)?, ctx.power(y, two)?])?;
        let d = b.add(&[one, b.multiply(&[b.integer(-1)?, square])?])?;
        let sin = b.divide(b.multiply(&[two, y])?, d)?;
        let cos = b.divide(b.add(&[one, square])?, d)?;
        let neg = |v| b.multiply(&[b.integer(-1)?, v]);
        // Rotate by an exact quarter-turn without rewriting the input angle.
        let (sin, cos) = match rotation {
            0 => (sin, cos),
            1 => (cos, neg(sin)?),
            2 => (neg(sin)?, neg(cos)?),
            3 => (neg(cos)?, sin),
            _ => unreachable!(),
        };
        let transformed =
            verin_rewriting::substitute_exact(ctx, e, &[(self.s, sin), (self.c, cos)])?;
        let differential = b.divide(b.multiply(&[two, transformed])?, d)?;
        let differential = match ctx.view(differential)? {
            NodeView::Guarded { value, .. } => value,
            _ => differential,
        };
        let at = if b.real {
            let (s, c) = match rotation {
                0 => (self.s, self.c),
                1 => (neg(self.c)?, self.s),
                2 => (neg(self.s)?, neg(self.c)?),
                3 => (self.c, neg(self.s)?),
                _ => unreachable!(),
            };
            b.divide(s, b.add(&[one, c])?)?
        } else {
            let j = if self.sign == 1 {
                one
            } else {
                b.square_root(b.integer(-1)?)?
            };
            let z = b.function("exp", b.multiply(&[j, u])?)?;
            b.divide(
                b.add(&[z, b.integer(-1)?])?,
                b.multiply(&[j, b.add(&[z, one])?])?,
            )?
        };
        let Some(v) = change::rational_at(b, y, differential, at, self.real)? else {
            return Ok(None);
        };
        b.divide(v, du).map(Some)
    }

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

/// A finite set of integer harmonics lies in one Laurent extension.
/// Compute (C+jS)^n in the paired basis instead of introducing a new
/// variable for each angle. Bound expansion, not the input frequency.
fn harmonics(
    b: &Builder<'_, '_>,
    e: Expr,
    waves: &[(Expr, Expr, bool)],
) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let hyper = waves[0].2;
    let x = b.variable;
    let c = b.function(if hyper { "cosh" } else { "cos" }, x)?;
    let s = b.function(if hyper { "sinh" } else { "sin" }, x)?;
    let sign = b.integer(if hyper { 1 } else { -1 })?;
    let mut powers = vec![(c, s)];
    let mut replacements = vec![];
    for &(v, u, h) in waves {
        if h != hyper {
            return Ok(None);
        }
        if u == x {
            continue;
        }
        let NodeView::Call {
            function,
            arguments: &[n, y],
        } = ctx.view(u)?
        else {
            return Ok(None);
        };
        if function != B::Multiply.id() || y != x {
            return Ok(None);
        }
        let Some(n @ 2..=16) = reading::integer_exponent(ctx, n)? else {
            return Ok(None);
        };
        let NodeView::Call { function, .. } = ctx.view(v)? else {
            return Ok(None);
        };
        let Some((sine, _)) = head(ctx, function) else {
            return Ok(None);
        };
        while powers.len() < n as usize {
            let (a, d) = powers[powers.len() - 1];
            powers.push((
                b.add(&[b.multiply(&[a, c])?, b.multiply(&[sign, d, s])?])?,
                b.add(&[b.multiply(&[a, s])?, b.multiply(&[d, c])?])?,
            ));
        }
        let (a, d) = powers[n as usize - 1];
        replacements.push((v, if sine { d } else { a }));
    }
    if replacements.is_empty() {
        return Ok(None);
    }
    let reduced = verin_rewriting::substitute_exact(ctx, e, &replacements)?;
    integrate(b, reduced)
}

pub(super) fn integrate(b: &Builder<'_, '_>, e: Expr) -> Result<Option<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    let mut stack = vec![e];
    let mut seen = IdSet::default();
    let mut waves = vec![];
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
                && reading::integer_exponent(ctx, n)?.is_some_and(|n| n.unsigned_abs() <= 64) =>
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
                waves.push((v, u, hyper));
            }
            _ => return Ok(None),
        }
    }
    let Some(&(_, u, hyper)) = waves.first() else {
        return Ok(None);
    };
    if waves.iter().any(|&(_, a, h)| (a, h) != (u, hyper)) {
        return harmonics(b, e, &waves);
    }
    let Some(du) = derivative(b, u)? else {
        return Ok(None);
    };
    if du == b.integer(0)? {
        return Ok(None);
    }
    if !matches!(ctx.view(du)?, NodeView::Integer(_) | NodeView::Rational(_)) {
        let mut dep = Dependence::new(x);
        let nonzero = ctx.construct_builtin(B::NotEqual, &[du, b.integer(0)?])?;
        if dep.mentions(ctx, du)?
            || verin_rewriting::decide_condition(ctx, nonzero)?
                .where_defined(crate::DOMAIN_IS_ATTACHED)
                != verin_kernel::Truth::True
        {
            return Ok(None);
        }
    }
    let s = b.function(if hyper { "sinh" } else { "sin" }, u)?;
    let c = b.function(if hyper { "cosh" } else { "cos" }, u)?;
    let e = if let Some(t) = tan {
        verin_rewriting::substitute_exact(ctx, e, &[(t, b.divide(s, c)?)])?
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
    let real = b.real
        && ctx
            .facts(u)?
            .domain
            .standard
            .contains(verin_kernel::StandardDomain::REALS);
    let w = Wave {
        b,
        s,
        c,
        sign: if hyper { 1 } else { -1 },
        real,
    };
    let [(den, d)] = r.denominator.terms() else {
        if let Some(v) = w.periodic(&r, i, u, du)? {
            return Ok(Some(v));
        }
        // A real circular chart may omit only a genuine pole of the input.
        // Try all four exact quarter-turns, starting with the unrotated chart.
        if b.real && !hyper {
            for (rotation, (s, c)) in [(0, -1), (-1, 0), (0, 1), (1, 0)].into_iter().enumerate() {
                let mut point = [Integer::ZERO, Integer::ZERO];
                point[i] = Integer::from_i64(s);
                point[1 - i] = Integer::from_i64(c);
                let den = r
                    .denominator
                    .evaluate(&point, ctx.run())
                    .map_err(crate::polynomial_error)?;
                if den.is_zero()
                    && !r
                        .numerator
                        .evaluate(&point, ctx.run())
                        .map_err(crate::polynomial_error)?
                        .is_zero()
                {
                    return w.rational(e, u, du, rotation);
                }
            }
            return Ok(None);
        }
        return w.rational(e, u, du, 0);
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
