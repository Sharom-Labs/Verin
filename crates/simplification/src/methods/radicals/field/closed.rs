//! Bounded exact evaluation when every principal square root stays in a
//! small real multiquadratic field. No approximation decides a branch.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, Integer, NodeView, Rational};

use super::{
    Form, MAX_RADICAND, add, count_primes, gcd, integer, invert, multiply, number, square_free,
};
use crate::rewrite::{half, product, small_integer, sum};

const MAX_NODES: usize = 384;

struct Reader {
    left: usize,
    primes: u64,
    denested: bool,
}

pub(in crate::methods::radicals) fn normalize(
    ctx: &Ctx<'_>,
    input: Expr,
) -> Result<Option<Expr>, Error> {
    // Don't build field elements for the common case of plain polynomial
    // arithmetic or a sum of ordinary square roots.
    let mut pending = MAX_NODES;
    if !has_nested_root(ctx, input, &mut pending)? {
        return Ok(None);
    }
    let mut reader = Reader {
        left: MAX_NODES,
        primes: 1,
        denested: false,
    };
    let Some(form) = reader.read(ctx, input)? else {
        return Ok(None);
    };
    if !reader.denested {
        return Ok(None);
    }
    Ok(Some(render(ctx, &form, half(ctx)?)?))
}

pub(super) fn form(ctx: &Ctx<'_>, input: Expr) -> Result<Option<Form>, Error> {
    Reader {
        left: MAX_NODES,
        primes: 1,
        denested: false,
    }
    .read(ctx, input)
}

pub(super) fn render(ctx: &Ctx<'_>, form: &Form, half: Expr) -> Result<Expr, Error> {
    let mut terms = Vec::with_capacity(form.len());
    for (&d, q) in form {
        let coefficient = ctx.rational(q.clone())?;
        terms.push(if d == 1 {
            coefficient
        } else {
            product(
                ctx,
                &[
                    coefficient,
                    ctx.power(ctx.integer(Integer::from_i64(d as i64))?, half)?,
                ],
            )?
        });
    }
    sum(ctx, &terms)
}

fn half_exponent(ctx: &Ctx<'_>, e: Expr) -> Result<Option<i64>, Error> {
    let NodeView::Rational(q) = ctx.view(e)? else {
        return Ok(None);
    };
    if q.denominator().to_i64() != Some(2) {
        return Ok(None);
    }
    Ok(q.numerator().to_i64().filter(|n| matches!(n, -1 | 1)))
}

fn has_nested_root(ctx: &Ctx<'_>, e: Expr, left: &mut usize) -> Result<bool, Error> {
    let Some(remaining) = left.checked_sub(1) else {
        return Ok(false);
    };
    *left = remaining;
    if let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    {
        if function == B::Power.id()
            && let [base, exponent] = arguments
        {
            return Ok((half_exponent(ctx, *exponent)?.is_some()
                && matches!(ctx.view(*base)?, NodeView::Call { .. }))
                || has_nested_root(ctx, *base, left)?);
        }
        if function == B::Add.id() || function == B::Multiply.id() {
            for &arg in arguments {
                if has_nested_root(ctx, arg, left)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

fn rational_form(q: Rational) -> Form {
    if q.is_zero() {
        Form::new()
    } else {
        Form::from([(1, q)])
    }
}

fn bounded(form: &Form) -> bool {
    form.values()
        .all(|q| q.numerator().bit_length().max(q.denominator().bit_length()) <= 512)
}

impl Reader {
    fn read(&mut self, ctx: &Ctx<'_>, input: Expr) -> Result<Option<Form>, Error> {
        let Some(left) = self.left.checked_sub(1) else {
            return Ok(None);
        };
        self.left = left;
        if let Some(q) = number(ctx, input)? {
            let form = rational_form(q);
            return Ok(bounded(&form).then_some(form));
        }
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(input)?
        else {
            return Ok(None);
        };
        let result = if function == B::Add.id() || function == B::Multiply.id() {
            let is_sum = function == B::Add.id();
            let mut out = if is_sum {
                Form::new()
            } else {
                rational_form(Rational::ONE)
            };
            for &arg in arguments {
                let Some(form) = self.read(ctx, arg)? else {
                    return Ok(None);
                };
                if is_sum {
                    for (d, q) in form {
                        add(ctx, &mut out, d, q)?;
                    }
                } else {
                    out = multiply(ctx, &out, &form)?;
                }
                if !bounded(&out) {
                    return Ok(None);
                }
            }
            out
        } else if function == B::Power.id() {
            let [base, exponent] = arguments else {
                return Ok(None);
            };
            let Some(mut base) = self.read(ctx, *base)? else {
                return Ok(None);
            };
            if let Some(n) =
                small_integer(ctx, *exponent)?.filter(|n| (1..=8).contains(&n.unsigned_abs()))
            {
                if n < 0 {
                    let Some(inv) = invert(ctx, &base)? else {
                        return Ok(None);
                    };
                    base = inv;
                }
                let mut out = base.clone();
                for _ in 1..n.unsigned_abs() {
                    out = multiply(ctx, &out, &base)?;
                    if !bounded(&out) {
                        return Ok(None);
                    }
                }
                out
            } else {
                let Some(n) = half_exponent(ctx, *exponent)? else {
                    return Ok(None);
                };
                let Some(root) = self.square_root(ctx, base)? else {
                    return Ok(None);
                };
                if n > 0 {
                    root
                } else {
                    let Some(inv) = invert(ctx, &root)? else {
                        return Ok(None);
                    };
                    inv
                }
            }
        } else {
            return Ok(None);
        };
        Ok(bounded(&result).then_some(result))
    }

    fn square_root(&mut self, ctx: &Ctx<'_>, mut form: Form) -> Result<Option<Form>, Error> {
        let a = form.remove(&1).unwrap_or(Rational::ZERO);
        if form.is_empty() {
            return self.root_of_rational(&a);
        }
        let Some((d, b)) = form.pop_first() else {
            return Ok(None);
        };
        if !form.is_empty() || a.signum() <= 0 {
            return Ok(None);
        }
        let run = ctx.run();
        let delta = a
            .multiply(&a, run)?
            .subtract(&b.multiply(&b, run)?.multiply(&integer(d), run)?, run)?;
        let Some(discriminant) = exact_rational_root(&delta)? else {
            return Ok(None);
        };
        let half = Rational::from_i128_ratio(1, 2)?;
        let u = a.add(&discriminant, run)?.multiply(&half, run)?;
        let v = a.subtract(&discriminant, run)?.multiply(&half, run)?;
        let (Some(mut output), Some(other)) =
            (self.root_of_rational(&u)?, self.root_of_rational(&v)?)
        else {
            return Ok(None);
        };
        // u >= v >= 0. The sign of b determines the cross term in
        // (sqrt(u) ± sqrt(v))², and that candidate is nonnegative.
        for (d, q) in other {
            add(
                ctx,
                &mut output,
                d,
                if b.signum() < 0 { q.negate() } else { q },
            )?;
        }
        self.denested = true;
        Ok(Some(output))
    }

    fn root_of_rational(&mut self, q: &Rational) -> Result<Option<Form>, Error> {
        if q.is_zero() {
            return Ok(Some(Form::new()));
        }
        if let Some(root) = exact_rational_root(q)? {
            return Ok(Some(rational_form(root)));
        }
        let (Some(n), Some(d)) = (
            q.numerator().to_i64().and_then(|n| u64::try_from(n).ok()),
            q.denominator().to_i64().map(|n| n as u64),
        ) else {
            return Ok(None);
        };
        let Some(radicand) = n.checked_mul(d).filter(|r| *r <= MAX_RADICAND) else {
            return Ok(None);
        };
        let (scale, key) = square_free(radicand);
        self.primes *= key / gcd(self.primes, key);
        if self.primes > MAX_RADICAND || count_primes(self.primes) > 5 {
            return Ok(None);
        }
        let coefficient = Rational::from_i128_ratio(i128::from(scale), i128::from(d))?;
        Ok(Some(Form::from([(key, coefficient)])))
    }
}

fn exact_rational_root(q: &Rational) -> Result<Option<Rational>, Error> {
    let (Some(n), Some(d)) = (
        q.numerator().to_i64().and_then(|n| u64::try_from(n).ok()),
        q.denominator().to_i64().map(|n| n as u64),
    ) else {
        return Ok(None);
    };
    let (u, v) = (n.isqrt(), d.isqrt());
    if u * u != n || v * v != d {
        return Ok(None);
    }
    Ok(Some(Rational::from_i128_ratio(
        i128::from(u),
        i128::from(v),
    )?))
}
