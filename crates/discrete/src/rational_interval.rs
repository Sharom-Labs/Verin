//! A finite sum of exact rational expressions can evaluate its lexical
//! body directly at integer points, without rebuilding an expression at
//! each point. Keep the input's arithmetic structure so a pole cannot be
//! hidden by cancellation. Sum the fractions in a balanced tree to
//! combine operands of similar sizes. Reduced partial sums keep shared
//! denominator factors from accumulating in the larger fractions.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};

use super::MAX_TERMS;

pub(super) fn sum(
    ctx: &Ctx<'_>,
    lambda: Expr,
    start: Expr,
    end: Expr,
) -> Result<Option<Expr>, Error> {
    let (NodeView::Integer(start), NodeView::Integer(end)) = (ctx.view(start)?, ctx.view(end)?)
    else {
        return Ok(None);
    };
    let Some(lo) = start.to_i64() else {
        return Ok(None);
    };
    let Some(hi) = end.to_i64() else {
        return Ok(None);
    };
    let span = i128::from(hi) - i128::from(lo) + 1;
    if !(8..=i128::from(MAX_TERMS)).contains(&span) {
        return Ok(None);
    }
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let Some(body) = Evaluation::read(ctx, body, &mut 64)? else {
        return Ok(None);
    };
    let Some(value) = body.total(ctx, lo, span as u64)? else {
        return Ok(None);
    };
    ctx.rational(value).map(Some)
}

#[derive(Clone, Copy)]
struct Fraction(i128, i128);

impl Fraction {
    fn add(self, other: Self) -> Option<Self> {
        if self.1 == other.1 {
            return Some(Self(self.0.checked_add(other.0)?, self.1));
        }
        Some(Self(
            self.0
                .checked_mul(other.1)?
                .checked_add(other.0.checked_mul(self.1)?)?,
            self.1.checked_mul(other.1)?,
        ))
    }

    fn multiply(self, other: Self) -> Option<Self> {
        Some(Self(
            self.0.checked_mul(other.0)?,
            self.1.checked_mul(other.1)?,
        ))
    }

    fn power(self, exponent: i64) -> Option<Self> {
        let (n, d) = if exponent < 0 {
            if self.0 == 0 {
                return None;
            }
            (self.1, self.0)
        } else {
            (self.0, self.1)
        };
        let power = exponent.unsigned_abs() as u32;
        Some(Self(n.checked_pow(power)?, d.checked_pow(power)?))
    }
}

enum Evaluation {
    Constant(Fraction),
    Index,
    Power(Box<Self>, i64),
    Add(Vec<Self>),
    Multiply(Vec<Self>),
}

impl Evaluation {
    fn read(ctx: &Ctx<'_>, expr: Expr, fuel: &mut usize) -> Result<Option<Self>, Error> {
        if *fuel == 0 {
            return Ok(None);
        }
        *fuel -= 1;
        Ok(Some(match ctx.view(expr)? {
            NodeView::Slot(0) => Self::Index,
            NodeView::Integer(n) => {
                let Some(n) = n.to_i128() else {
                    return Ok(None);
                };
                Self::Constant(Fraction(n, 1))
            }
            NodeView::Rational(q) => {
                let (Some(n), Some(d)) = (q.numerator().to_i128(), q.denominator().to_i128())
                else {
                    return Ok(None);
                };
                Self::Constant(Fraction(n, d))
            }
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == B::Power.id() => {
                let NodeView::Integer(exponent) = ctx.view(exponent)? else {
                    return Ok(None);
                };
                let Some(exponent) = exponent
                    .to_i64()
                    .filter(|e| *e != 0 && e.unsigned_abs() <= 32)
                else {
                    return Ok(None);
                };
                let Some(base) = Self::read(ctx, base, fuel)? else {
                    return Ok(None);
                };
                Self::Power(Box::new(base), exponent)
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                if arguments.len() > *fuel {
                    return Ok(None);
                }
                let mut parts = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let Some(part) = Self::read(ctx, argument, fuel)? else {
                        return Ok(None);
                    };
                    parts.push(part);
                }
                if function == B::Add.id() {
                    Self::Add(parts)
                } else {
                    Self::Multiply(parts)
                }
            }
            _ => return Ok(None),
        }))
    }

    fn at(&self, index: i64) -> Option<Fraction> {
        match self {
            Self::Constant(fraction) => Some(*fraction),
            Self::Index => Some(Fraction(i128::from(index), 1)),
            Self::Power(base, exponent) => base.at(index)?.power(*exponent),
            Self::Add(parts) => parts
                .iter()
                .try_fold(Fraction(0, 1), |sum, part| sum.add(part.at(index)?)),
            Self::Multiply(parts) => parts.iter().try_fold(Fraction(1, 1), |product, part| {
                product.multiply(part.at(index)?)
            }),
        }
    }

    fn total(&self, ctx: &Ctx<'_>, start: i64, count: u64) -> Result<Option<Rational>, Error> {
        ctx.check()?;
        // Accumulate small groups in machine arithmetic first. If such a
        // group overflows, split it further instead of giving up on the range.
        if count <= 4 {
            let sum = (0..count).try_fold(Fraction(0, 1), |sum, offset| {
                sum.add(self.at(start + offset as i64)?)
            });
            if let Some(Fraction(n, d)) = sum {
                return Ok(Some(Rational::from_i128_ratio(n, d)?));
            }
            if count == 1 {
                return Ok(None);
            }
        }
        let half = count / 2;
        let Some(left) = self.total(ctx, start, half)? else {
            return Ok(None);
        };
        let Some(right) = self.total(ctx, start + half as i64, count - half)? else {
            return Ok(None);
        };
        Ok(Some(left.add(&right, ctx.run())?))
    }
}
