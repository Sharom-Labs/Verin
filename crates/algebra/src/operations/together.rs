//! `together`: one fraction over a common denominator, `n / d`, where `d`
//! is the least common multiple of the denominators as products of their
//! factors (structural: no polynomial gcd, numerators are not expanded).
//! `1/x + 1/y` is `(x + y)/(x·y)`; `1/x + 1/x**2` is `(x + 1)/x²`.
//!
//! Definedness is kept: when a denominator moves into a numerator, as in
//! `1/(1/(x + 1) + 1)`, its factors become guards (`x + 1 ≠ 0`). A value
//! with a part that may be infinite is left as built.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, Integer, NodeView, Value};

use super::guarded_operation;
use crate::convert::{Exponent, exponent, product, sum};

pub(crate) fn together_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    guarded_operation(ctx, "together", "expansion", arguments, |value, input| {
        // `a/b + c/d = (a·d + b·c)/(b·d)` fails where a part may be
        // infinite (`1/x + 1/x` is 0 at `x = ∞`, `2·x/x²` is undefined
        // there): such a value is left as built, as `expand` leaves it.
        if ctx.may_be_infinite(value)? {
            return Ok(value);
        }
        let form = Together {
            ctx,
            memo: IdMap::default(),
        }
        .form(value)?;
        let mut denominator = Vec::with_capacity(form.factors.len() + 1);
        if form.scale != Integer::ONE {
            denominator.push(ctx.integer(form.scale.clone())?);
        }
        for (base, power) in &form.factors {
            denominator.push(power_expression(ctx, *base, *power)?);
        }
        let mut parts = vec![form.numerator];
        if !denominator.is_empty() {
            let bottom = product(ctx, &denominator)?;
            parts.push(ctx.power(bottom, ctx.integer(Integer::from_i64(-1))?)?);
        }
        let result = product(ctx, &parts)?;
        input.redescribe(
            &[],
            form.conditions,
            "construction builds the result from the input's own parts, and a \
             denominator that moves up leaves its factors as conditions",
        );
        Ok(result)
    })
}

/// `numerator / (scale * Π base**power)`, defined where `conditions` hold.
#[derive(Clone)]
struct Form {
    numerator: Expr,
    scale: Integer,
    factors: Vec<(Expr, u64)>,
    conditions: Vec<Expr>,
}

struct Together<'a, 'w> {
    ctx: &'a Ctx<'w>,
    memo: IdMap<Expr, Form>,
}

impl Together<'_, '_> {
    fn whole(&self, numerator: Expr) -> Form {
        Form {
            numerator,
            scale: Integer::ONE,
            factors: Vec::new(),
            conditions: Vec::new(),
        }
    }

    fn form(&mut self, e: Expr) -> Result<Form, Error> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(known.clone());
        }
        let ctx = self.ctx;
        ctx.check()?;
        let form = match ctx.view(e)? {
            NodeView::Rational(value) => Form {
                numerator: ctx.integer(value.numerator().clone())?,
                scale: value.denominator().clone(),
                factors: Vec::new(),
                conditions: Vec::new(),
            },
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                let mut forms = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    forms.push(self.form(argument)?);
                }
                self.add(&forms)?
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut forms = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    forms.push(self.form(argument)?);
                }
                self.multiply(&forms)?
            }
            NodeView::Call {
                function,
                arguments: &[base, power],
            } if function == BuiltinFunction::Power.id() => match exponent(ctx, power)? {
                Exponent::Natural(n) => {
                    let inner = self.form(base)?;
                    self.power(&inner, n)?
                }
                Exponent::NegativeInteger(n) => {
                    let inner = self.form(base)?;
                    self.reciprocal_power(&inner, n)?
                }
                Exponent::Root { negative: true, .. } => {
                    // b**(-r) = 1/b**r, with `b**r` a denominator factor.
                    let positive = ctx.power(e, ctx.integer(Integer::from_i64(-1))?)?;
                    Form {
                        numerator: ctx.integer(Integer::ONE)?,
                        scale: Integer::ONE,
                        factors: vec![(positive, 1)],
                        conditions: Vec::new(),
                    }
                }
                _ => self.whole(e),
            },
            _ => self.whole(e),
        };
        self.memo.insert(e, form.clone());
        Ok(form)
    }

    fn add(&self, forms: &[Form]) -> Result<Form, Error> {
        let ctx = self.ctx;
        let run = ctx.run();
        let mut scale = Integer::ONE;
        let mut factors: Vec<(Expr, u64)> = Vec::new();
        let mut conditions = Vec::new();
        for form in forms {
            let gcd = scale.gcd(&form.scale, run)?;
            scale = scale.multiply(&form.scale.divide_floor(&gcd, run)?.0, run)?;
            for &(base, power) in &form.factors {
                match factors.iter_mut().find(|(b, _)| *b == base) {
                    Some(entry) => entry.1 = entry.1.max(power),
                    None => factors.push((base, power)),
                }
            }
            union(&mut conditions, &form.conditions);
        }
        let mut terms = Vec::with_capacity(forms.len());
        for form in forms {
            let mut parts = vec![form.numerator];
            let multiplier = scale.divide_floor(&form.scale, run)?.0;
            if multiplier != Integer::ONE {
                parts.push(ctx.integer(multiplier)?);
            }
            for &(base, power) in &factors {
                let own = form
                    .factors
                    .iter()
                    .find(|(b, _)| *b == base)
                    .map_or(0, |(_, p)| *p);
                if power > own {
                    parts.push(power_expression(ctx, base, power - own)?);
                }
            }
            terms.push(product(ctx, &parts)?);
        }
        Ok(Form {
            numerator: sum(ctx, &terms)?,
            scale,
            factors,
            conditions,
        })
    }

    fn multiply(&self, forms: &[Form]) -> Result<Form, Error> {
        let ctx = self.ctx;
        let mut numerators = Vec::with_capacity(forms.len());
        let mut scale = Integer::ONE;
        let mut factors: Vec<(Expr, u64)> = Vec::new();
        let mut conditions = Vec::new();
        for form in forms {
            numerators.push(form.numerator);
            scale = scale.multiply(&form.scale, ctx.run())?;
            for &(base, power) in &form.factors {
                match factors.iter_mut().find(|(b, _)| *b == base) {
                    Some(entry) => {
                        entry.1 = entry.1.checked_add(power).ok_or_else(too_large)?;
                    }
                    None => factors.push((base, power)),
                }
            }
            union(&mut conditions, &form.conditions);
        }
        Ok(Form {
            numerator: product(ctx, &numerators)?,
            scale,
            factors,
            conditions,
        })
    }

    fn power(&self, form: &Form, n: u64) -> Result<Form, Error> {
        let ctx = self.ctx;
        let exponent = u32::try_from(n).map_err(|_| too_large())?;
        Ok(Form {
            numerator: power_expression(ctx, form.numerator, n)?,
            scale: form.scale.power(exponent, ctx.run())?,
            factors: form
                .factors
                .iter()
                .map(|&(base, power)| Ok((base, times(power, n)?)))
                .collect::<Result<_, Error>>()?,
            conditions: form.conditions.clone(),
        })
    }

    /// `form ** -n`: the denominator moves up, the numerator's factors down.
    fn reciprocal_power(&self, form: &Form, n: u64) -> Result<Form, Error> {
        let ctx = self.ctx;
        let exponent = u32::try_from(n).map_err(|_| too_large())?;
        let mut conditions = form.conditions.clone();
        let zero = ctx.integer(Integer::ZERO)?;
        let mut up = Vec::with_capacity(form.factors.len() + 1);
        if form.scale != Integer::ONE {
            up.push(ctx.integer(form.scale.power(exponent, ctx.run())?)?);
        }
        for &(base, power) in &form.factors {
            union(
                &mut conditions,
                &[ctx.construct_builtin(BuiltinFunction::NotEqual, &[base, zero])?],
            );
            up.push(power_expression(ctx, base, times(power, n)?)?);
        }
        let mut scale = Integer::ONE;
        let mut factors = Vec::new();
        for (factor, power) in self.factors_of(form.numerator)? {
            let power = times(power, n)?;
            match ctx.view(factor)? {
                NodeView::Integer(value) => {
                    let magnitude = value
                        .abs()
                        .power(u32::try_from(power).map_err(|_| too_large())?, ctx.run())?;
                    scale = scale.multiply(&magnitude, ctx.run())?;
                    if value.is_negative() && power % 2 == 1 {
                        up.push(ctx.integer(Integer::from_i64(-1))?);
                    }
                }
                _ => factors.push((factor, power)),
            }
        }
        Ok(Form {
            numerator: product(ctx, &up)?,
            scale,
            factors,
            conditions,
        })
    }

    /// A numerator as factors with natural exponents.
    fn factors_of(&self, e: Expr) -> Result<Vec<(Expr, u64)>, Error> {
        let ctx = self.ctx;
        let parts: Vec<Expr> = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => arguments.to_vec(),
            _ => vec![e],
        };
        let mut factors = Vec::with_capacity(parts.len());
        for part in parts {
            if let NodeView::Call {
                function,
                arguments: &[base, power],
            } = ctx.view(part)?
                && function == BuiltinFunction::Power.id()
                && let Exponent::Natural(n) = exponent(ctx, power)?
            {
                factors.push((base, n));
                continue;
            }
            factors.push((part, 1));
        }
        Ok(factors)
    }
}

fn power_expression(ctx: &Ctx<'_>, base: Expr, power: u64) -> Result<Expr, Error> {
    if power == 1 {
        return Ok(base);
    }
    let exponent = i64::try_from(power).map_err(|_| too_large())?;
    ctx.power(base, ctx.integer(Integer::from_i64(exponent))?)
}

/// The exponent of `(b**power)**n`.
fn times(power: u64, n: u64) -> Result<u64, Error> {
    power.checked_mul(n).ok_or_else(too_large)
}

fn union(conditions: &mut Vec<Expr>, more: &[Expr]) {
    for &condition in more {
        if !conditions.contains(&condition) {
            conditions.push(condition);
        }
    }
}

fn too_large() -> Error {
    crate::error::from_polynomial(verin_polynomials::PolynomialError::ExponentOverflow)
}
