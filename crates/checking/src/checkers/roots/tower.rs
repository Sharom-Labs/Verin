//! Present the quotient by triangular relations rather than trusting a
//! multiplication table. Each radical has its own generator, with repeated
//! occurrences sharing a slot. Only the defining relations go into search.
use super::{
    certificate, minimal,
    reading::{number, read_lambda},
    real,
};
use crate::checkers::solutions::{
    attempt,
    witness::{combination, pack},
};
use crate::core::{
    closed::{Kind, Op},
    isolation::{self as check, Interval},
    solutions::{horner, substitute},
};
use cedar_arithmetic::{Integer, Rational as Q};
use cedar_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView};
use cedar_polynomials::{ComplexBox, IntegerPolynomial as Poly, RationalPolynomial as P};

fn binary(op: Op, a: Kind, b: Kind) -> Kind {
    Kind::Binary(op, Box::new(a), Box::new(b))
}
fn point(q: Q) -> Interval {
    Interval {
        lo: q.clone(),
        hi: q,
    }
}
fn copy(a: &Interval) -> Interval {
    Interval {
        lo: a.lo.clone(),
        hi: a.hi.clone(),
    }
}
fn bounds(ctx: &Ctx<'_>, a: &Interval, b: &Interval, sum: bool) -> Result<Option<Interval>, Error> {
    let r = ctx.run();
    let c = if sum {
        Interval {
            lo: a.lo.add(&b.lo, r)?,
            hi: a.hi.add(&b.hi, r)?,
        }
    } else {
        let mut corners = [
            a.lo.multiply(&b.lo, r)?,
            a.hi.multiply(&b.lo, r)?,
            a.lo.multiply(&b.hi, r)?,
            a.hi.multiply(&b.hi, r)?,
        ];
        corners.sort();
        Interval {
            lo: corners[0].clone(),
            hi: corners[3].clone(),
        }
    };
    let ok = if sum {
        check::sum(a, b, &c, r)
    } else {
        check::product(a, b, &c, r)
    };
    Ok((attempt(ok)? == Some(true)).then_some(c))
}
// Prove the two exact endpoint inverses by singleton products; no
// trust in reciprocal search. Refuse an interval meeting zero.
fn inverse(ctx: &Ctx<'_>, x: &Interval) -> Result<Option<Interval>, Error> {
    let r = ctx.run();
    if attempt(check::less(&Q::ZERO, &x.lo, r))? != Some(true)
        && attempt(check::less(&x.hi, &Q::ZERO, r))? != Some(true)
    {
        return Ok(None);
    }
    let a = Interval {
        lo: x.hi.reciprocal()?,
        hi: x.lo.reciprocal()?,
    };
    for (u, v) in [(&x.hi, &a.lo), (&x.lo, &a.hi)] {
        if attempt(check::product(
            &point(u.clone()),
            &point(v.clone()),
            &point(Q::ONE),
            r,
        ))? != Some(true)
        {
            return Ok(None);
        }
    }
    Ok(Some(a))
}
struct Tower {
    literals: Vec<Q>,
    atoms: Vec<(Expr, Option<Interval>)>,
    relations: Vec<Kind>,
    budget: usize,
}
impl Tower {
    fn lit(&mut self, q: Q) -> Kind {
        let i = self.literals.len();
        self.literals.push(q);
        Kind::Literal(i)
    }
    fn read(
        &mut self,
        ctx: &Ctx<'_>,
        e: Expr,
        depth: usize,
    ) -> Result<Option<(Kind, Option<Interval>)>, Error> {
        if depth == 0 || self.budget == 0 || self.atoms.len() >= 12 {
            return Ok(None);
        }
        self.budget -= 1;
        if let Some(q) = number(ctx, e)? {
            return Ok(Some((self.lit(q.clone()), Some(point(q)))));
        }
        if let Some(i) = self.atoms.iter().position(|(x, _)| *x == e) {
            return Ok(Some((Kind::Atom(i), self.atoms[i].1.as_ref().map(copy))));
        }
        let NodeView::Call {
            function: f,
            arguments: args,
        } = ctx.view(e)?
        else {
            return Ok(None);
        };
        let r = ctx.run();
        if f == B::Add.id() || f == B::Multiply.id() {
            let sum = f == B::Add.id();
            let z = if sum { Q::ZERO } else { Q::ONE };
            let mut tree = self.lit(z.clone());
            let mut area = Some(point(z));
            for &a in args {
                let Some((v, b)) = self.read(ctx, a, depth - 1)? else {
                    return Ok(None);
                };
                tree = binary(if sum { Op::Add } else { Op::Multiply }, tree, v);
                area = match (area, b) {
                    (Some(a), Some(b)) => bounds(ctx, &a, &b, sum)?,
                    _ => None,
                };
            }
            return Ok(Some((tree, area)));
        }
        let &[a, b] = args else { return Ok(None) };
        let (g, area) = if f == B::Power.id() {
            let Some(ex) = number(ctx, b)? else {
                return Ok(None);
            };
            let (Some(n @ -1..=32), Some(d @ 1..=32)) =
                (ex.numerator().to_i64(), ex.denominator().to_i64())
            else {
                return Ok(None);
            };
            let Some((base, range)) = self.read(ctx, a, depth - 1)? else {
                return Ok(None);
            };
            if n == 0 || n < 0 && d != 1 {
                return Ok(None);
            }
            if n < 0 {
                let Some(x) = range else { return Ok(None) };
                let Some(y) = inverse(ctx, &x)? else {
                    return Ok(None);
                };
                let z = Kind::Atom(self.atoms.len());
                (
                    binary(
                        Op::Add,
                        binary(Op::Multiply, base, z),
                        self.lit(Q::ONE.negate()),
                    ),
                    Some(y),
                )
            } else {
                let pow = if n == 1 {
                    base
                } else {
                    binary(
                        Op::Power(None),
                        base,
                        self.lit(Q::from_integer(Integer::from_i64(n))),
                    )
                };
                if d == 1 {
                    let mut out = range.as_ref().map(copy);
                    for _ in 1..n {
                        if let (Some(a), Some(b)) = (&out, &range) {
                            out = bounds(ctx, a, b, false)?
                        }
                    }
                    return Ok(Some((pow, out)));
                }
                let y = Kind::Atom(self.atoms.len());
                let lhs = binary(
                    Op::Power(None),
                    y,
                    self.lit(Q::from_integer(Integer::from_i64(d))),
                );
                let rhs = binary(Op::Multiply, self.lit(Q::ONE.negate()), pow);
                let mut area = None;
                if (n, d) == (1, 2)
                    && let Some(x) = range
                    && let Some(s) = minimal::area(ctx, e, 128)?
                {
                    // Pad the proposal to cover propagated input error. The
                    // extracted test proves both squared bounds and the sign.
                    let eps = Q::new(Integer::ONE, Integer::ONE.shift_left(80), r)?;
                    let c = Interval {
                        lo: s.real_lower.subtract(&eps, r)?.max(Q::ZERO),
                        hi: s.real_upper.add(&eps, r)?,
                    };
                    if attempt(check::radical(&x, &c, r))? == Some(true) {
                        area = Some(c)
                    }
                }
                (binary(Op::Add, lhs, rhs), area)
            }
        } else if Some(f) == ctx.registry().function("root") {
            let (Some(q), NodeView::Integer(k)) = (read_lambda(ctx, a)?, ctx.view(b)?) else {
                return Ok(None);
            };
            let Some(i) = k.to_i64().and_then(|x| usize::try_from(x).ok()) else {
                return Ok(None);
            };
            let area = if let Some(a) = real::indexed(ctx, &q, i)? {
                Some(a)
            } else if let Some(a) = certificate::indexed(ctx, &q, i)? {
                if a.imaginary_lower.is_zero() && a.imaginary_upper.is_zero() {
                    Some(Interval {
                        lo: a.real_lower,
                        hi: a.real_upper,
                    })
                } else {
                    None
                }
            } else {
                return Ok(None);
            };
            let coeffs = pack(&P::from_integer_polynomial(&q), &mut self.literals);
            let Some(h) = attempt(horner(&coeffs, true, &self.literals, r))? else {
                return Ok(None);
            };
            (substitute(&h.tree, &[Kind::Atom(self.atoms.len())]), area)
        } else {
            return Ok(None);
        };
        let i = self.atoms.len();
        self.atoms.push((e, area.as_ref().map(copy)));
        self.relations.push(g);
        Ok(Some((Kind::Atom(i), area)))
    }
}

pub(super) fn vanishes(
    ctx: &Ctx<'_>,
    e: Expr,
    q: &Poly,
) -> Result<Option<Option<Interval>>, Error> {
    if !matches!(q.degree(), Some(1..=48)) {
        return Ok(None);
    }
    let mut t = Tower {
        literals: vec![],
        atoms: vec![],
        relations: vec![],
        budget: 128,
    };
    let Some((mut tree, area)) = t.read(ctx, e, 32)? else {
        return Ok(None);
    };
    let width = t.atoms.len().max(1);
    // Even a generator used only in another relation is a total scalar.
    for i in 0..t.atoms.len() {
        tree = binary(
            Op::Add,
            tree,
            binary(Op::Multiply, t.lit(Q::ZERO), Kind::Atom(i)),
        )
    }
    let p = pack(&P::from_integer_polynomial(q), &mut t.literals);
    let Some(h) = attempt(horner(&p, true, &t.literals, ctx.run()))? else {
        return Ok(None);
    };
    let expr = substitute(&h.tree, std::slice::from_ref(&tree));
    let Some(c) = combination(ctx, width, &expr, t.relations, &mut t.literals)? else {
        return Ok(None);
    };
    let ok = attempt(check::annuls(width, &p, &tree, c, &t.literals, ctx.run()))?;
    Ok((ok == Some(true)).then_some(area))
}

pub(super) fn identifies(ctx: &Ctx<'_>, e: Expr, q: &Poly, a: &Interval) -> Result<bool, Error> {
    let Some(Some(b)) = vanishes(ctx, e, q)? else {
        return Ok(false);
    };
    Ok(attempt(check::contains(a, &b, ctx.run()))? == Some(true))
}

fn negate(a: &Interval) -> Interval {
    Interval {
        lo: a.hi.negate(),
        hi: a.lo.negate(),
    }
}

type Coordinates = (Interval, Interval);

fn multiply(ctx: &Ctx<'_>, x: &Coordinates, y: &Coordinates) -> Result<Option<Coordinates>, Error> {
    let (Some(ac), Some(bd), Some(ad), Some(bc)) = (
        bounds(ctx, &x.0, &y.0, false)?,
        bounds(ctx, &x.1, &y.1, false)?,
        bounds(ctx, &x.0, &y.1, false)?,
        bounds(ctx, &x.1, &y.0, false)?,
    ) else {
        return Ok(None);
    };
    Ok(bounds(ctx, &ac, &negate(&bd), true)?.zip(bounds(ctx, &ad, &bc, true)?))
}

// A numerical hint proposes a nonnegative magnitude. Exact squared
// inequalities and the separately checked branch justify the enclosure.
fn proposed_sqrt(ctx: &Ctx<'_>, x: &Interval, lo: Q, hi: Q) -> Result<Option<Interval>, Error> {
    let run = ctx.run();
    let eps = Q::new(Integer::ONE, Integer::ONE.shift_left(80), run)?;
    let r = Interval {
        lo: lo.subtract(&eps, run)?.max(Q::ZERO),
        hi: hi.add(&eps, run)?,
    };
    Ok((attempt(check::radical(x, &r, run))? == Some(true)).then_some(r))
}

fn coordinates(
    ctx: &Ctx<'_>,
    e: Expr,
    depth: usize,
    fuel: &mut usize,
) -> Result<Option<Coordinates>, Error> {
    if depth == 0 || *fuel == 0 {
        return Ok(None);
    }
    *fuel -= 1;
    let zero = || point(Q::ZERO);
    if let Some(q) = number(ctx, e)? {
        return Ok(Some((point(q), zero())));
    }
    let NodeView::Call {
        function: f,
        arguments: args,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if f == B::Add.id() || f == B::Multiply.id() {
        let sum = f == B::Add.id();
        let mut out = (point(if sum { Q::ZERO } else { Q::ONE }), zero());
        for &a in args {
            let Some(v) = coordinates(ctx, a, depth - 1, fuel)? else {
                return Ok(None);
            };
            let next = if sum {
                bounds(ctx, &out.0, &v.0, true)?.zip(bounds(ctx, &out.1, &v.1, true)?)
            } else {
                multiply(ctx, &out, &v)?
            };
            let Some(v) = next else {
                return Ok(None);
            };
            out = v;
        }
        return Ok(Some(out));
    }
    let &[a, b] = args else {
        return Ok(None);
    };
    if Some(f) == ctx.registry().function("root") {
        let (Some(q), NodeView::Integer(k)) = (read_lambda(ctx, a)?, ctx.view(b)?) else {
            return Ok(None);
        };
        let Some(i) = k.to_i64().and_then(|x| usize::try_from(x).ok()) else {
            return Ok(None);
        };
        return Ok(certificate::indexed(ctx, &q, i)?.map(|b| {
            (
                Interval {
                    lo: b.real_lower,
                    hi: b.real_upper,
                },
                Interval {
                    lo: b.imaginary_lower,
                    hi: b.imaginary_upper,
                },
            )
        }));
    }
    if f != B::Power.id() {
        return Ok(None);
    }
    let Some(exp) = number(ctx, b)? else {
        return Ok(None);
    };
    let (Some(n), Some(d)) = (exp.numerator().to_i64(), exp.denominator().to_i64()) else {
        return Ok(None);
    };
    if d == 4 && matches!(n, 1 | 3) && number(ctx, a)? == Some(Q::ONE.negate()) {
        let Some(hint) = minimal::area(ctx, e, 128)? else {
            return Ok(None);
        };
        let half = Q::new(Integer::ONE, Integer::from_i64(2), ctx.run())?;
        let Some(r) = proposed_sqrt(
            ctx,
            &point(half),
            hint.imaginary_lower,
            hint.imaginary_upper,
        )?
        else {
            return Ok(None);
        };
        return Ok(Some((if n == 1 { copy(&r) } else { negate(&r) }, r)));
    }
    let Some(v) = coordinates(ctx, a, depth - 1, fuel)? else {
        return Ok(None);
    };
    if d == 1 && (1..=32).contains(&n) {
        let mut out = (copy(&v.0), copy(&v.1));
        for _ in 1..n {
            let Some(x) = multiply(ctx, &out, &v)? else {
                return Ok(None);
            };
            out = x;
        }
        return Ok(Some(out));
    }
    if (n, d) != (1, 2) || !v.1.lo.is_zero() || !v.1.hi.is_zero() {
        return Ok(None);
    }
    let run = ctx.run();
    let neg = attempt(check::less(&v.0.hi, &Q::ZERO, run))? == Some(true);
    let Some(hint) = minimal::area(ctx, e, 128)? else {
        return Ok(None);
    };
    let (x, lo, hi) = if neg {
        (negate(&v.0), hint.imaginary_lower, hint.imaginary_upper)
    } else {
        (v.0, hint.real_lower, hint.real_upper)
    };
    let Some(r) = proposed_sqrt(ctx, &x, lo, hi)? else {
        return Ok(None);
    };
    Ok(Some(if neg { (zero(), r) } else { (r, zero()) }))
}

pub(super) fn identifies_complex(
    ctx: &Ctx<'_>,
    e: Expr,
    q: &Poly,
    a: &ComplexBox,
) -> Result<bool, Error> {
    let Some((re, im)) = coordinates(ctx, e, 24, &mut 128)? else {
        return Ok(false);
    };
    let a_re = Interval {
        lo: a.real_lower.clone(),
        hi: a.real_upper.clone(),
    };
    let a_im = Interval {
        lo: a.imaginary_lower.clone(),
        hi: a.imaginary_upper.clone(),
    };
    Ok(
        attempt(check::contains(&a_re, &re, ctx.run()))? == Some(true)
            && attempt(check::contains(&a_im, &im, ctx.run()))? == Some(true)
            && vanishes(ctx, e, q)?.is_some(),
    )
}

/// Equality does not need minimality: both expressions must be roots of
/// the same polynomial, inside the same certified singleton.
pub(super) fn same(ctx: &Ctx<'_>, e: Expr, value: Expr, q: &Poly) -> Result<bool, Error> {
    if let NodeView::Call {
        function,
        arguments: &[lambda, k],
    } = ctx.view(value)?
        && Some(function) == ctx.registry().function("root")
        && read_lambda(ctx, lambda)?.as_ref() == Some(q)
        && let NodeView::Integer(k) = ctx.view(k)?
        && let Some(i) = k.to_i64().and_then(|k| usize::try_from(k).ok())
    {
        if let Some(a) = real::indexed(ctx, q, i)? {
            return identifies(ctx, e, q, &a);
        }
        if let Some(a) = certificate::indexed(ctx, q, i)? {
            return identifies_complex(ctx, e, q, &a);
        }
    }
    let Some(Some(a)) = vanishes(ctx, e, q)? else {
        return Ok(false);
    };
    let Some(Some(b)) = vanishes(ctx, value, q)? else {
        return Ok(false);
    };
    let hull = Interval {
        lo: a.lo.clone().min(b.lo.clone()),
        hi: a.hi.clone().max(b.hi.clone()),
    };
    Ok(
        attempt(check::contains(&hull, &a, ctx.run()))? == Some(true)
            && attempt(check::contains(&hull, &b, ctx.run()))? == Some(true)
            && real::singleton(ctx, q, &hull)?,
    )
}
