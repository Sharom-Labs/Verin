//! Exact enclosing intervals for finite real expressions. Correlations may
//! widen an interval; an overlap is never a witness. Infinity is an endpoint
//! marker only, never an expression evaluated by this analysis.
use std::cmp::Ordering;

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FactBits, IdMap, Integer, NodeView, Rational,
    StandardDomain, Truth,
};

use super::bounds::{Bounds, interval, literal};

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
enum Cut {
    Below,
    At(Rational),
    Above,
}

impl Cut {
    fn sign(&self) -> i32 {
        match self {
            Self::Below => -1,
            Self::At(q) => q.signum(),
            Self::Above => 1,
        }
    }
}

#[derive(Clone)]
struct End {
    cut: Cut,
    open: bool,
}

impl End {
    fn point(q: Rational) -> Self {
        Self {
            cut: Cut::At(q),
            open: false,
        }
    }

    fn add(&self, rhs: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        // Used on two lower or two upper ends, never opposite infinities.
        let cut = match (&self.cut, &rhs.cut) {
            (Cut::At(a), Cut::At(b)) => Cut::At(a.add(b, ctx.run())?),
            (a @ (Cut::Below | Cut::Above), _) => a.clone(),
            (_, b) => b.clone(),
        };
        Ok(Self {
            cut,
            open: self.open || rhs.open,
        })
    }

    fn multiply(&self, rhs: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        let sign = self.cut.sign() * rhs.cut.sign();
        // A zero at a corner can also be attained with the other operand
        // in the interior. Close it conservatively (sign facts can reopen it).
        if sign == 0 {
            return Ok(Self::point(zero()));
        }
        let cut = match (&self.cut, &rhs.cut) {
            (Cut::At(a), Cut::At(b)) => Cut::At(a.multiply(b, ctx.run())?),
            _ if sign < 0 => Cut::Below,
            _ => Cut::Above,
        };
        Ok(Self {
            cut,
            open: self.open || rhs.open,
        })
    }

    fn power(&self, n: i64, ctx: &Ctx<'_>) -> Result<Self, Error> {
        let cut = match &self.cut {
            Cut::At(a) => Cut::At(a.power(n, ctx.run())?),
            Cut::Below if n % 2 == 1 => Cut::Below,
            _ => Cut::Above,
        };
        Ok(Self {
            cut,
            open: self.open,
        })
    }

    fn before(&self, rhs: &Self, strict: bool) -> bool {
        self.cut < rhs.cut || (self.cut == rhs.cut && (!strict || self.open || rhs.open))
    }
}

struct Range {
    lo: End,
    hi: End,
}

impl Range {
    fn all() -> Self {
        Self {
            lo: End {
                cut: Cut::Below,
                open: true,
            },
            hi: End {
                cut: Cut::Above,
                open: true,
            },
        }
    }

    fn point(q: Rational) -> Self {
        let end = End::point(q);
        Self {
            lo: end.clone(),
            hi: end,
        }
    }

    fn lower(&mut self, bound: End) {
        if bound.cut > self.lo.cut || (bound.cut == self.lo.cut && bound.open) {
            self.lo = bound;
        }
    }

    fn upper(&mut self, bound: End) {
        if bound.cut < self.hi.cut || (bound.cut == self.hi.cut && bound.open) {
            self.hi = bound;
        }
    }

    fn clamp(&mut self, bounds: &Bounds) {
        if let Some((q, open)) = &bounds.lower {
            self.lower(End {
                cut: Cut::At(q.clone()),
                open: *open,
            });
        }
        if let Some((q, open)) = &bounds.upper {
            self.upper(End {
                cut: Cut::At(q.clone()),
                open: *open,
            });
        }
        for end in [&mut self.lo, &mut self.hi] {
            if let Cut::At(q) = &end.cut
                && bounds.excluded.contains(q)
            {
                end.open = true;
            }
        }
    }

    fn add(&self, rhs: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        Ok(Self {
            lo: self.lo.add(&rhs.lo, ctx)?,
            hi: self.hi.add(&rhs.hi, ctx)?,
        })
    }

    fn multiply(&self, rhs: &Self, ctx: &Ctx<'_>) -> Result<Self, Error> {
        let mut lo = self.lo.multiply(&rhs.lo, ctx)?;
        let mut hi = lo.clone();
        for (a, b) in [
            (&self.lo, &rhs.hi),
            (&self.hi, &rhs.lo),
            (&self.hi, &rhs.hi),
        ] {
            let end = a.multiply(b, ctx)?;
            lo = hull_end(lo, end.clone(), Ordering::Less);
            hi = hull_end(hi, end, Ordering::Greater);
        }
        Ok(Self { lo, hi })
    }

    fn power(&self, n: i64, ctx: &Ctx<'_>) -> Result<Self, Error> {
        let a = self.lo.power(n, ctx)?;
        let b = self.hi.power(n, ctx)?;
        Ok(if n % 2 == 1 || self.lo.cut.sign() >= 0 {
            Self { lo: a, hi: b }
        } else if self.hi.cut.sign() <= 0 {
            Self { lo: b, hi: a }
        } else {
            Self {
                lo: End::point(zero()),
                hi: hull_end(a, b, Ordering::Greater),
            }
        })
    }

    fn singleton(&self) -> bool {
        self.lo.cut == self.hi.cut && !self.lo.open && !self.hi.open
    }
}

fn hull_end(mut a: End, b: End, direction: Ordering) -> End {
    match b.cut.cmp(&a.cut) {
        Ordering::Equal => {
            a.open &= b.open;
            a
        }
        other if other == direction => b,
        _ => a,
    }
}

fn zero() -> Rational {
    Rational::from_integer(Integer::ZERO)
}

fn small(end: &End) -> bool {
    match &end.cut {
        Cut::At(q) => q.numerator().bit_length() <= 1024 && q.denominator().bit_length() <= 1024,
        _ => true,
    }
}

pub(super) fn decide(
    ctx: &Ctx<'_>,
    condition: Expr,
    bounds: &IdMap<Expr, Bounds>,
) -> Result<Truth, Error> {
    Check {
        ctx,
        bounds,
        left: 64,
    }
    .decide(condition)
}

struct Check<'a, 'w> {
    ctx: &'a Ctx<'w>,
    bounds: &'a IdMap<Expr, Bounds>,
    left: usize,
}

impl Check<'_, '_> {
    fn step(&mut self) -> Result<bool, Error> {
        if self.left == 0 {
            return Ok(false);
        }
        self.left -= 1;
        self.ctx.check()?;
        Ok(true)
    }

    fn decide(&mut self, c: Expr) -> Result<Truth, Error> {
        if !self.step()? {
            return Ok(Truth::Unknown);
        }
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(c)?
        else {
            return Ok(Truth::Unknown);
        };
        let is = |f: F| f.id() == function;
        if is(F::And) || is(F::Or) {
            let (sufficient, identity) = if is(F::And) {
                (Truth::False, Truth::True)
            } else {
                (Truth::True, Truth::False)
            };
            let mut all = true;
            for &part in arguments {
                let got = self.decide(part)?;
                if got == sufficient {
                    return Ok(sufficient);
                }
                all &= got == identity;
                if self.left == 0 {
                    return Ok(Truth::Unknown);
                }
            }
            return Ok(if all { identity } else { Truth::Unknown });
        }
        if is(F::Not)
            && let &[part] = arguments
        {
            return Ok(match self.decide(part)? {
                Truth::True => Truth::False,
                Truth::False => Truth::True,
                _ => Truth::Unknown,
            });
        }
        let &[a, b] = arguments else {
            return Ok(Truth::Unknown);
        };
        if ![
            F::Equal,
            F::NotEqual,
            F::Less,
            F::Greater,
            F::LessOrEqual,
            F::GreaterOrEqual,
        ]
        .into_iter()
        .any(is)
        {
            return Ok(Truth::Unknown);
        }
        let (Some(a), Some(b)) = (self.read(a)?, self.read(b)?) else {
            return Ok(Truth::Unknown);
        };
        let (yes, no) = if is(F::Equal) || is(F::NotEqual) {
            let same = a.singleton() && b.singleton() && a.lo.cut == b.lo.cut;
            let apart = a.hi.before(&b.lo, true) || b.hi.before(&a.lo, true);
            if is(F::Equal) {
                (same, apart)
            } else {
                (apart, same)
            }
        } else {
            let (a, b) = if is(F::Greater) || is(F::GreaterOrEqual) {
                (b, a)
            } else {
                (a, b)
            };
            let strict = is(F::Less) || is(F::Greater);
            (a.hi.before(&b.lo, strict), b.hi.before(&a.lo, !strict))
        };
        Ok(if yes && !no {
            Truth::True
        } else if no && !yes {
            Truth::False
        } else {
            Truth::Unknown
        })
    }

    fn read(&mut self, e: Expr) -> Result<Option<Range>, Error> {
        if !self.step()? {
            return Ok(None);
        }
        let ctx = self.ctx;
        if let Some(q) = literal(ctx, e)? {
            let range = Range::point(q);
            return Ok(small(&range.lo).then_some(range));
        }
        let facts = ctx.facts(e)?;
        if !facts.is_finite_scalar() || !facts.domain.standard.contains(StandardDomain::REALS) {
            return Ok(None);
        }
        let mut range = match ctx.view(e)? {
            NodeView::Symbol(id) => {
                let mut range = Range::all();
                if let Some(set) = ctx.symbol_definition(id)?.domain {
                    let mut bounds = Bounds::default();
                    interval(ctx, set, &mut bounds)?;
                    range.clamp(&bounds);
                }
                range
            }
            NodeView::Call {
                function,
                arguments,
            } if function == F::Add.id() || function == F::Multiply.id() => {
                let multiply = function == F::Multiply.id();
                let mut acc = Range::point(Rational::from_integer(if multiply {
                    Integer::ONE
                } else {
                    Integer::ZERO
                }));
                for &a in arguments {
                    let Some(value) = self.read(a)? else {
                        return Ok(None);
                    };
                    acc = if multiply {
                        acc.multiply(&value, ctx)?
                    } else {
                        acc.add(&value, ctx)?
                    };
                    if !small(&acc.lo) || !small(&acc.hi) {
                        return Ok(None);
                    }
                }
                acc
            }
            NodeView::Call {
                function,
                arguments: &[base, exp],
            } if function == F::Power.id() => {
                let NodeView::Integer(n) = ctx.view(exp)? else {
                    return Ok(None);
                };
                let Some(n) = n.to_i64().filter(|n| (1..=8).contains(n)) else {
                    return Ok(None);
                };
                let Some(base) = self.read(base)? else {
                    return Ok(None);
                };
                base.power(n, ctx)?
            }
            // Bounds on an opaque real subexpression are still valid on its
            // defined domain. Do not try evaluating it or infer a witness.
            _ => Range::all(),
        };
        if let Some(bounds) = self.bounds.get(&e) {
            range.clamp(bounds);
        }
        let f = |bit| facts.bits.contains(bit);
        if f(FactBits::NONNEGATIVE) || f(FactBits::POSITIVE) || f(FactBits::ZERO) {
            range.lower(End {
                cut: Cut::At(zero()),
                open: f(FactBits::POSITIVE) || f(FactBits::NONZERO),
            });
        }
        if f(FactBits::NONPOSITIVE) || f(FactBits::NEGATIVE) || f(FactBits::ZERO) {
            range.upper(End {
                cut: Cut::At(zero()),
                open: f(FactBits::NEGATIVE) || f(FactBits::NONZERO),
            });
        }
        Ok(
            (!range.hi.before(&range.lo, true) && small(&range.lo) && small(&range.hi))
                .then_some(range),
        )
    }
}
