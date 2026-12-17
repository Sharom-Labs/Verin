use super::jet::Stop::Unsupported;
use super::jet::{Check, Jet, Key, Outer, Stop, int};
use crate::checkers::{gaussian::Gaussian as G, roots::reading::number};
use cedar_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational as Q};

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
        super::rational(ctx, e)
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
        for c in cs {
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
            let p = number(ctx, *p)?.ok_or(Unsupported)?;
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
            Outer::Exp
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
            && matches!(super::rational(ctx,*p),Some((n,1)) if n>0)
        {
            return real_polynomial(ctx, *a, x, depth + 1);
        }
    }
    Ok(false)
}

pub(super) fn verify(ctx: &Ctx<'_>, expression: Expr, s: &Expansion) -> Check<bool> {
    let run = ctx.run();
    let mut reader = Reader {
        ctx,
        path: &s.path,
        cap: s.order.clone().max(Q::ZERO).add(&int(4), run)?,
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
