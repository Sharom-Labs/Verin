//! Kernel handles → germs in z=t^(1/d). The old sparse reader supplies
//! valuation *hints*, never a proof. Negative degrees are external factors;
//! every division of a jet by z is explicitly checked by `Remove`.
use super::{Check, Expansion, G, Key, Path, Q, Reader, Unsupported, int, number, optional};
use crate::checkers::closed;
use crate::core::{
    closed::Exact,
    jet::{self, Germ as E, Mono},
};
use crate::scalars::finite_symbol;
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};

struct Chart<'a, 'w> {
    ctx: &'a Ctx<'w>,
    path: &'a Path,
    d: i64,
    parameter: Option<Expr>,
    remaining: usize,
}

/// z^shift times body. All shifts are bounded before being combined.
struct Local(i64, E);
fn leaf(scalar: G, degree: usize, logs: usize, param: usize) -> E {
    E::Leaf(Mono {
        scalar,
        degree,
        logs,
        param,
    })
}
fn lit(c: G) -> E {
    leaf(c, 0, 0, 0)
}
fn plus(a: E, b: E) -> E {
    E::Add(Box::new(a), Box::new(b))
}
fn times(a: E, b: E) -> E {
    E::Mul(Box::new(a), Box::new(b))
}
fn scale(c: G, a: E) -> E {
    times(lit(c), a)
}
fn exp(a: E) -> E {
    E::Compose(false, Box::new(a))
}
fn bounded(n: i64) -> Check<i64> {
    if n.unsigned_abs() <= 256 {
        Ok(n)
    } else {
        Err(Unsupported)
    }
}
impl Local {
    fn at(self, k: i64) -> Check<E> {
        let shift = bounded(self.0 - k)?;
        Ok(if shift == 0 {
            self.1
        } else if shift > 0 {
            times(leaf(G::ONE, shift as usize, 0, 0), self.1)
        } else {
            E::Remove((-shift) as usize, Box::new(self.1))
        })
    }
    fn add(self, b: Self) -> Check<Self> {
        let k = self.0.min(b.0);
        Ok(Self(k, plus(self.at(k)?, b.at(k)?)))
    }
    fn mul(self, b: Self) -> Check<Self> {
        Ok(Self(bounded(self.0 + b.0)?, times(self.1, b.1)))
    }
}
impl Chart<'_, '_> {
    fn degree(&self, q: &Q) -> Check<i64> {
        let q = q.multiply(&int(self.d), self.ctx.run())?;
        if !q.is_integer() {
            return Err(Unsupported);
        }
        bounded(q.numerator().to_i64().ok_or(Unsupported)?)
    }
    fn reader(&self) -> Reader<'_, '_> {
        Reader {
            ctx: self.ctx,
            path: self.path,
            cap: int(32),
            remaining: 1024,
        }
    }
    /// b=c*t^v*(1-u). A wrong valuation or c cannot bypass the core:
    /// only a vanishing u is accepted by log(1-u).
    fn unit(&mut self, base: Expr, p: Option<&Q>, depth: u32) -> Check<Local> {
        let run = self.ctx.run();
        let hint = self.reader().read(base, false, depth)?;
        let v = hint.valuation();
        let c = hint.terms.get(&Key::new(v.clone())).ok_or(Unsupported)?;
        if p.is_none_or(|p| !p.is_integer()) {
            if c != &G::ONE {
                return Err(Unsupported);
            }
            if !v.is_zero()
                && self.path.side == 0
                && !(v == &Q::ONE && super::real_polynomial(self.ctx, base, self.path.x, depth)?)
            {
                return Err(Unsupported);
            }
        }
        let k = self.degree(v)?;
        let body = self.read(base, false, depth)?.at(k)?;
        let u = plus(lit(G::ONE), scale(c.reciprocal(run)?.negate(), body));
        let log = E::Compose(true, Box::new(u));
        if let Some(p) = p {
            let exponent = self.degree(&v.multiply(p, run)?)?;
            let factor = if c == &G::ONE {
                G::ONE
            } else {
                // Only integral exponents reach a non-unit scalar.
                let crate::core::gaussian::PowerResult::Value(f) =
                    c.power(&G::real(p.clone()), run)?
                else {
                    return Err(Unsupported);
                };
                f
            };
            Ok(Local(
                exponent,
                scale(factor, exp(scale(G::real(p.clone()), log))),
            ))
        } else {
            Ok(Local(0, plus(leaf(G::real(v.clone()), 0, 1, 0), log)))
        }
    }
    fn read(&mut self, e: Expr, coeff: bool, depth: u32) -> Check<Local> {
        if depth > 64 || self.remaining == 0 {
            return Err(Unsupported);
        }
        self.remaining -= 1;
        let ctx = self.ctx;
        let next = depth + 1;
        if let Some(q) = number(ctx, e)? {
            return Ok(Local(0, lit(G::real(q))));
        }
        if e == self.path.x {
            if coeff {
                return Err(Unsupported);
            }
            let sign = G::from_i64(if self.path.side < 0 { -1 } else { 1 });
            if self.path.side.abs() == 2 {
                return Ok(Local(-self.d, lit(sign)));
            }
            if self.path.center.is_zero() {
                return Ok(Local(self.d, lit(sign)));
            }
            return Ok(Local(
                0,
                plus(
                    lit(G::real(self.path.center.clone())),
                    leaf(sign, self.d as usize, 0, 0),
                ),
            ));
        }
        if matches!(ctx.view(e)?, NodeView::Symbol(_)) {
            // At an infinite parameter c, (x + 1)*c - c is not x*c.
            if !finite_symbol(ctx, e)? || *self.parameter.get_or_insert(e) != e {
                return Err(Unsupported);
            }
            return Ok(Local(0, leaf(G::ONE, 0, 0, 1)));
        }
        let NodeView::Call {
            function: f,
            arguments: args,
        } = ctx.view(e)?
        else {
            return Err(Unsupported);
        };
        if f == B::Add.id() || f == B::Multiply.id() {
            if args.len() > 64 {
                return Err(Unsupported);
            }
            let (a, rest) = args.split_first().ok_or(Unsupported)?;
            let mut out = self.read(*a, coeff, next)?;
            for &x in rest {
                let b = self.read(x, coeff, next)?;
                out = if f == B::Add.id() {
                    out.add(b)?
                } else {
                    out.mul(b)?
                };
            }
            return Ok(out);
        }
        if f == B::Power.id()
            && let &[a, p] = args
        {
            if let Some(q) = number(ctx, p)? {
                if q.abs() > int(64) || q.is_zero() {
                    return Err(Unsupported);
                }
                if q.is_integer() && q.signum() > 0 {
                    let mut b = self.read(a, coeff, next)?;
                    for _ in 1..q.numerator().to_i64().ok_or(Unsupported)? {
                        b = b.mul(self.read(a, coeff, next)?)?;
                    }
                    return Ok(b);
                }
                if !coeff {
                    return self.unit(a, Some(&q), next);
                }
                if let Exact::Number(c) = closed::evaluate(ctx, e)? {
                    return Ok(Local(0, lit(c)));
                }
            } else if !coeff {
                let log = self.unit(a, None, next)?;
                let u = log.mul(self.read(p, false, next)?)?.at(0)?;
                return Ok(Local(0, exp(u)));
            }
            return Err(Unsupported);
        }
        let &[a] = args else { return Err(Unsupported) };
        if f == B::Log.id() {
            if !coeff {
                return self.unit(a, None, next);
            }
            if a == self.reader().basis()? {
                let sign = if self.path.side.abs() == 2 { -1 } else { 1 };
                return Ok(Local(0, leaf(G::from_i64(sign), 0, 1, 0)));
            }
        }
        if coeff {
            return Err(Unsupported);
        }
        if f == B::Exp.id() {
            return Ok(Local(0, exp(self.read(a, false, next)?.at(0)?)));
        }
        if f == B::Sin.id() || f == B::Cos.id() {
            return Ok(Local(0, self.circular(a, next, f == B::Sin.id())?));
        }
        if f == B::Tan.id() {
            let sin = self.circular(a, next, true)?;
            let cos = self.circular(a, next, false)?;
            // The argument is checked to vanish. cos is a unit; check
            // this explicitly, as for every other reciprocal.
            let log = E::Compose(
                true,
                Box::new(plus(lit(G::ONE), scale(G::from_i64(-1), cos))),
            );
            return Ok(Local(0, times(sin, exp(scale(G::from_i64(-1), log)))));
        }
        Err(Unsupported)
    }
    fn circular(&mut self, a: Expr, depth: u32, sin: bool) -> Check<E> {
        let x = self.read(a, false, depth)?.at(0)?;
        let y = self.read(a, false, depth)?.at(0)?;
        let l = exp(scale(G::UNIT, x));
        let r = exp(scale(G::UNIT.negate(), y));
        let run = self.ctx.run();
        let half = G::from_i64(2).reciprocal(run)?;
        Ok(if sin {
            scale(
                half.multiply(&G::UNIT.negate(), run)?,
                plus(l, scale(G::from_i64(-1), r)),
            )
        } else {
            scale(half, plus(l, r))
        })
    }
    fn check(&self, a: Local, b: Local, k: i64, logs: usize) -> Check<bool> {
        let base = a.0.min(b.0).min(k);
        let n = bounded(k - base)? as usize;
        match jet::check(&a.at(base)?, &b.at(base)?, n, logs, self.ctx.run()) {
            Err(verin_arithmetic::ArithmeticError::NotDetermined) => Err(Unsupported),
            v => Ok(v?),
        }
    }
}
fn series(ctx: &Ctx<'_>, e: Expr, s: &Expansion) -> Check<bool> {
    let mut chart = Chart {
        ctx,
        path: &s.path,
        d: 1,
        parameter: None,
        remaining: 512,
    };
    for q in std::iter::once(&s.order).chain(s.terms.iter().map(|(q, _)| q)) {
        if !q.is_integer() {
            let d = q.denominator().to_i64().ok_or(Unsupported)?;
            if d > 64 {
                return Err(Unsupported);
            }
            chart.d = chart.d.max(d);
        }
    }
    let src = chart.read(e, false, 0)?;
    let mut rhs = Local(0, lit(G::ZERO));
    if s.terms.len() > 96 {
        return Err(Unsupported);
    }
    for (q, c) in &s.terms {
        let degree = chart.degree(q)?;
        let v = chart.read(*c, true, 0)?.at(0)?;
        rhs = rhs.add(Local(degree, v))?;
    }
    chart.check(src, rhs, chart.degree(&s.order)?, s.logs as usize)
}
pub(in crate::checkers) fn proved(ctx: &Ctx<'_>, e: Expr, s: &Expansion) -> Result<bool, Error> {
    Ok(optional(series(ctx, e, s))? == Some(true))
}

pub(in crate::checkers) fn scaled(
    ctx: &Ctx<'_>,
    e: Expr,
    x: Expr,
    to: Expr,
    side: i64,
    p: usize,
) -> Result<Option<E>, Error> {
    optional((|| {
        let path = Path::read(ctx, x, to, side)?;
        let mut chart = Chart {
            ctx,
            path: &path,
            d: 1,
            parameter: None,
            remaining: 512,
        };
        if p > 256 {
            return Err(Unsupported);
        }
        chart.read(e, false, 0)?.at(-(p as i64))
    })())
}
