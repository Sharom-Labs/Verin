mod chart;
use super::jet::Stop::Unsupported;
use super::jet::{Check, Jet, Key, Outer, Stop, int};
use crate::checkers::{gaussian::Gaussian as G, roots::reading::number};
use crate::scalars::finite_symbol;
pub(in crate::checkers) use chart::{proved, scaled};
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, NodeView, Rational as Q};

pub(super) fn optional<T>(v: Check<T>) -> Result<Option<T>, Error> {
    match v {
        Ok(v) => Ok(Some(v)),
        Err(Unsupported) => Ok(None),
        Err(Stop::Error(e)) => Err(e),
    }
}

pub(crate) struct Path {
    pub x: Expr,
    pub center: Q,
    /// ±2 for ±∞, ±1 for the right/left half-lines, zero for both.
    pub side: i64,
}
impl Path {
    pub(super) fn read(ctx: &Ctx<'_>, x: Expr, at: Expr, side: i64) -> Check<Self> {
        if !matches!(ctx.view(x)?, NodeView::Symbol(_)) || !(-1..=1).contains(&side) {
            return Err(Unsupported);
        }
        // The variable may tend to infinity, but it must be a number.
        let facts = ctx.stored_facts(x)?;
        if facts.domain.shape.is_some() || !facts.bits.contains(FactBits::SCALAR) {
            return Err(Unsupported);
        }
        if let Some(center) = number(ctx, at)? {
            return Ok(Self { x, center, side });
        }
        let NodeView::Call {
            function,
            arguments: [],
        } = ctx.view(at)?
        else {
            return Err(Unsupported);
        };
        if side != 0 {
            return Err(Unsupported);
        }
        let side = if function == B::Infinity.id() {
            2
        } else if function == B::NegativeInfinity.id() {
            -2
        } else {
            return Err(Unsupported);
        };
        Ok(Self {
            x,
            center: Q::ZERO,
            side,
        })
    }
}

pub(crate) struct Expansion {
    pub path: Path,
    pub order: Q,
    pub logs: u32,
    pub terms: Vec<(Q, Expr)>,
}

pub(crate) fn expansion(ctx: &Ctx<'_>, payload: &[Expr]) -> Result<Option<Expansion>, Error> {
    optional(header(ctx, payload))
}

fn header(ctx: &Ctx<'_>, payload: &[Expr]) -> Check<Expansion> {
    let &[_, x, at, up, side, result] = payload else {
        return Err(Unsupported);
    };
    let integer = |e| {
        super::rational(ctx, e)?
            .and_then(|(n, d)| (d == 1).then_some(n))
            .ok_or(Unsupported)
    };
    let path = Path::read(ctx, x, at, integer(side)?)?;
    let NodeView::Call {
        function,
        arguments: [v, a, s, first, end, l, cs @ ..],
    } = ctx.view(result)?
    else {
        return Err(Unsupported);
    };
    if ctx.registry().function(super::SERIES_EXPANSION_HEAD) != Some(function)
        || x != *v
        || integer(*s)? != path.side
        || number(ctx, *a)?.as_ref() != Some(&path.center)
    {
        return Err(Unsupported);
    }
    let order = number(ctx, *end)?.ok_or(Unsupported)?;
    let start = number(ctx, *first)?.ok_or(Unsupported)?;
    let logs = integer(*l)?;
    if !(0..=128).contains(&logs)
        || cs.len() > 1024
        || order.abs() > int(65)
        || start.abs() > int(128)
        || order <= number(ctx, up)?.ok_or(Unsupported)?
    {
        return Err(Unsupported);
    }
    let mut terms = vec![];
    let mut power = start.clone();
    if !cs.is_empty() {
        let run = ctx.run();
        let gap = order.subtract(&start, run)?;
        let step = int(cs.len() as i64)
            .reciprocal()
            .map_err(Error::from)?
            .multiply(&gap, run)?;
        if step.numerator().to_i64() != Some(1) {
            return Err(Unsupported);
        }
        let mut reader = Reader {
            ctx,
            path: &path,
            cap: Q::ONE,
            remaining: 4096,
        };
        for c in cs {
            // Coefficients are not arbitrary germs. In particular, a
            // malicious t^0 coefficient of x must not certify x at zero.
            if number(ctx, *c)?.is_none() && super::mentions(ctx, *c, x)? {
                reader.log_polynomial(*c, 0)?;
            }
            terms.push((power.clone(), *c));
            power = power.add(&step, run)?;
        }
    }
    if power != order {
        return Err(Unsupported);
    }
    Ok(Expansion {
        path,
        order,
        logs: logs as u32,
        terms,
    })
}

struct Reader<'a, 'w> {
    ctx: &'a Ctx<'w>,
    path: &'a Path,
    cap: Q,
    remaining: usize,
}

impl Reader<'_, '_> {
    // In a stored coefficient only the logarithm of the local coordinate
    // may contain x. At infinity the printed atom is log(±x) = -log t.
    fn basis(&self) -> Check<Expr> {
        let ctx = self.ctx;
        let minus = ctx.rational(int(-1))?;
        let x = self.path.x;
        let a = ctx.rational(self.path.center.clone())?;
        Ok(match self.path.side {
            2 => x,
            -2 => ctx.multiply(minus, x)?,
            -1 => ctx.add(a, ctx.multiply(minus, x)?)?,
            _ => ctx.add(x, ctx.multiply(minus, a)?)?,
        })
    }
    fn log_polynomial(&mut self, e: Expr, depth: u32) -> Check<()> {
        if self.remaining == 0 || depth > 96 || e == self.path.x {
            return Err(Unsupported);
        }
        self.remaining -= 1;
        if let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(e)?
        {
            if function == B::Log.id() && arguments == [self.basis()?] {
                return Ok(());
            }
            if function == B::Add.id() || function == B::Multiply.id() {
                for &arg in arguments {
                    self.log_polynomial(arg, depth + 1)?;
                }
                return Ok(());
            }
            if function == B::Power.id()
                && let &[a, n] = arguments
                && matches!(super::rational(self.ctx,n)?,Some((i,1)) if i>0)
            {
                return self.log_polynomial(a, depth + 1);
            }
        }
        if super::mentions(self.ctx, e, self.path.x)? {
            return Err(Unsupported);
        }
        Ok(())
    }
    fn read(&mut self, e: Expr, coefficient: bool, depth: u32) -> Check<Jet> {
        if depth > 96 || self.remaining == 0 {
            return Err(Unsupported);
        }
        self.remaining -= 1;
        let ctx = self.ctx;
        let run = ctx.run();
        if let Some(q) = number(ctx, e)? {
            return Ok(Jet::constant(&self.cap, G::real(q)));
        }
        if e == self.path.x {
            if coefficient {
                return Err(Unsupported);
            }
            let mut j = Jet::constant(&self.cap, G::real(self.path.center.clone()));
            j.insert(
                Key::new(int(if self.path.side.abs() == 2 { -1 } else { 1 })),
                G::from_i64(if self.path.side < 0 { -1 } else { 1 }),
                run,
            )?;
            return Ok(j);
        }
        if matches!(ctx.view(e)?, NodeView::Symbol(_)) {
            if !finite_symbol(ctx, e)? {
                return Err(Unsupported);
            }
            let mut k = Key::new(Q::ZERO);
            k.parameters.push(e.to_bits());
            return Ok(Jet::single(&self.cap, k, G::ONE));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return Err(Unsupported);
        };
        if function == B::Add.id() || function == B::Multiply.id() {
            let add = function == B::Add.id();
            let mut out = Jet::constant(&self.cap, if add { G::ZERO } else { G::ONE });
            for &arg in arguments {
                let v = self.read(arg, coefficient, depth + 1)?;
                if add {
                    out.add(&v, run)?;
                } else {
                    out = out.mul(&v, &self.cap, run)?;
                }
            }
            return Ok(out);
        }
        if let [base, p] = arguments
            && function == B::Power.id()
        {
            let Some(p) = number(ctx, *p)? else {
                let b = self.read(*base, coefficient, depth + 1)?;
                let log = b.unit(
                    None,
                    self.path.side != 0,
                    real_polynomial(ctx, *base, self.path.x, depth)?,
                    run,
                )?;
                let exponent = self.read(*p, coefficient, depth + 1)?;
                return log.mul(&exponent, &self.cap, run)?.exponential(run);
            };
            if p.abs() > int(64) || p.is_zero() {
                return Err(Unsupported);
            }
            let b = self.read(*base, coefficient, depth + 1)?;
            if p.is_integer() && p.signum() > 0 {
                let mut j = b.clone();
                for _ in 1..p.numerator().to_i64().ok_or(Unsupported)? {
                    j = j.mul(&b, &self.cap, run)?;
                }
                return Ok(j);
            }
            return b.unit(
                Some(&p),
                self.path.side != 0,
                real_polynomial(ctx, *base, self.path.x, depth)?,
                run,
            );
        }
        let &[u] = arguments else {
            return Err(Unsupported);
        };
        if coefficient && function == B::Log.id() && u == self.basis()? {
            let mut k = Key::new(Q::ZERO);
            k.log = 1;
            return Ok(Jet::single(
                &self.cap,
                k,
                G::from_i64(if self.path.side.abs() == 2 { -1 } else { 1 }),
            ));
        }
        let b = self.read(u, coefficient, depth + 1)?;
        if function == B::Log.id() {
            return b.unit(
                None,
                self.path.side != 0,
                real_polynomial(ctx, u, self.path.x, depth)?,
                run,
            );
        }
        let op = if function == B::Exp.id() {
            return b.exponential(run);
        } else if function == B::Sin.id() {
            Outer::Sin
        } else if function == B::Cos.id() {
            Outer::Cos
        } else {
            return Err(Unsupported);
        };
        b.compose(op, run)
    }
}

/// Do not infer the real-axis hypothesis from a finite prefix.
fn real_polynomial(ctx: &Ctx<'_>, e: Expr, x: Expr, depth: u32) -> Check<bool> {
    if depth > 96 {
        return Err(Unsupported);
    }
    if e == x || number(ctx, e)?.is_some() {
        return Ok(true);
    }
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    {
        if function == B::Add.id() || function == B::Multiply.id() {
            for &a in arguments {
                if !real_polynomial(ctx, a, x, depth + 1)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        if function == B::Power.id()
            && let [a, p] = arguments
            && matches!(super::rational(ctx,*p)?,Some((n,1)) if n>0)
        {
            return real_polynomial(ctx, *a, x, depth + 1);
        }
    }
    Ok(false)
}

pub(super) fn verify(ctx: &Ctx<'_>, expression: Expr, s: &Expansion) -> Check<bool> {
    let run = ctx.run();
    // A pole of order m consumes at least m extra coefficients. The
    // start is only a size hint; actual precision is checked below.
    let pole = s
        .terms
        .first()
        .map_or(Q::ZERO, |(p, _)| p.negate().max(Q::ZERO));
    let mut reader = Reader {
        ctx,
        path: &s.path,
        cap: s
            .order
            .clone()
            .max(Q::ZERO)
            .add(&int(4), run)?
            .add(&pole, run)?,
        remaining: 4096,
    };
    let mut diff = reader.read(expression, false, 0)?;
    for (power, c) in &s.terms {
        let coeff = reader.read(*c, true, 0)?;
        if coeff.terms.keys().any(|k| !k.power.is_zero()) || coeff.end.signum() <= 0 {
            return Err(Unsupported);
        }
        diff.add(&coeff.shift(power, &G::from_i64(-1), run)?, run)?;
    }
    if diff.end <= s.order {
        return Err(Unsupported);
    }
    let mut wrong = false;
    for k in diff.terms.keys() {
        if k.power < s.order || k.power == s.order && k.log > s.logs {
            if !k.parameters.is_empty() {
                return Err(Unsupported);
            }
            wrong = true;
        }
    }
    Ok(!wrong)
}

/// All terms of the first nonzero *formal* coefficient, sorted by log
/// degree. A symbolic coefficient can vanish after specialization. The
/// caller must establish nonvanishing before reading a pole or its sign.
#[derive(Debug)]
pub struct Leading {
    pub exponent: Q,
    pub by_log_power: Vec<(u32, Expr)>,
}

/// Independently check the leading expansion in the coordinate of the
/// series certificate (side -1, 0, +1; use 0 at either infinity).
/// `log_value` specializes the coefficient polynomial only. The caller
/// must prove log(t) = log_value and justify any subsequent varying-
/// parameter limit; this is NOT a uniform asymptotic in the parameters.
/// None means insufficient precision, an unproved guard, or unsupported
/// syntax. Never interpret it as a zero coefficient.
pub fn exact_leading(
    ctx: &Ctx<'_>,
    expression: Expr,
    x: Expr,
    at: Expr,
    side: i64,
    log_value: Option<Expr>,
) -> Result<Option<Leading>, Error> {
    optional(leading(ctx, expression, x, at, side, log_value))
}

fn leading(
    ctx: &Ctx<'_>,
    expression: Expr,
    x: Expr,
    at: Expr,
    side: i64,
    log_value: Option<Expr>,
) -> Check<Leading> {
    use std::collections::BTreeMap;
    let path = Path::read(ctx, x, at, side)?;
    let mut reader = Reader {
        ctx,
        path: &path,
        cap: int(6),
        remaining: 4096,
    };
    let j = reader.read(expression, false, 0)?;
    let exponent = j.terms.keys().next().ok_or(Unsupported)?.power.clone();
    let mut terms = BTreeMap::new();
    if let Some(value) = log_value {
        // Only polynomial substitutions independent of the local variable.
        if super::mentions(ctx, value, x)? {
            return Err(Unsupported);
        }
        reader.read(value, true, 0)?;
    }
    for (k, c) in j.terms.iter().take_while(|(k, _)| k.power == exponent) {
        if !c.is_real() {
            return Err(Unsupported);
        }
        let mut v = ctx.rational(c.real.clone())?;
        for &p in &k.parameters {
            v = ctx.multiply(v, Expr::from_bits(p))?;
        }
        let mut degree = k.log;
        if let Some(value) = log_value
            && degree != 0
        {
            v = ctx.multiply(v, ctx.power(value, ctx.rational(int(degree.into()))?)?)?;
            degree = 0;
        }
        if let Some(prev) = terms.remove(&degree) {
            v = ctx.add(prev, v)?;
        }
        terms.insert(degree, v);
    }
    Ok(Leading {
        exponent,
        by_log_power: terms.into_iter().collect(),
    })
}

/// The constant after removing exactly (log t)^k, for replay in t log t.
pub(crate) fn log_scalar(ctx: &Ctx<'_>, path: &Path, c: Expr, k: u32) -> Result<Option<Q>, Error> {
    let mut reader = Reader {
        ctx,
        path,
        cap: int(1),
        remaining: 512,
    };
    let Some(j) = optional(reader.read(c, true, 0))? else {
        return Ok(None);
    };
    let mut key = Key::new(Q::ZERO);
    key.log = k;
    Ok(j.terms
        .get(&key)
        .filter(|a| a.is_real() && j.terms.len() == 1)
        .map(|a| a.real.clone()))
}

/// Candidate for a pole at a finite point, always in the x-a coordinate.
/// Even a truncated or incorrectly normalized proposal is harmless: the
/// extracted checker must independently recover it after scaling.
pub(in crate::checkers) fn pole_hint(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    to: Expr,
) -> Result<Option<(usize, G)>, Error> {
    optional((|| {
        let path = Path::read(ctx, x, to, 0)?;
        let mut r = Reader {
            ctx,
            path: &path,
            cap: int(26),
            remaining: 1024,
        };
        let j = r.read(e, false, 0)?;
        let (k, c) = j.terms.first_key_value().ok_or(Unsupported)?;
        if k.power.signum() >= 0 || !k.power.is_integer() || k.log != 0 || !k.parameters.is_empty()
        {
            return Err(Unsupported);
        }
        Ok((
            k.power
                .numerator()
                .to_i64()
                .ok_or(Unsupported)?
                .unsigned_abs() as usize,
            c.clone(),
        ))
    })())
}
