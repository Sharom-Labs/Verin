//! Rational folds with exposed affine factors. For sums, partial fractions
//! along integer-shift orbits detect an antidifference, rather than matching
//! a telescoping template. For products each affine factor contributes a
//! rising factorial (written using the registered factorial head).

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, IdMap, Integer, NodeView, Rational, Truth,
};

use super::{binder, div, geometric::one, int, polynomial, rational, sub, truth};

const MAX_SPAN: i64 = 128;
const MAX_POWER: i64 = 32;

struct Factors {
    scale: Rational,
    affine: Vec<(Rational, i64)>,
    numerator: Vec<(Expr, u32)>,
}

impl Factors {
    fn read(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Self>, Error> {
        let mut f = Self {
            scale: one(),
            affine: Vec::new(),
            numerator: Vec::new(),
        };
        if !f.factor(ctx, e, 1)? {
            return Ok(None);
        }
        Ok(Some(f))
    }

    fn factor(&mut self, ctx: &Ctx<'_>, e: Expr, power: i64) -> Result<bool, Error> {
        ctx.check()?;
        if power.unsigned_abs() > MAX_POWER as u64 {
            return Ok(false);
        }
        if let Some(constant) = rational(ctx, e)? {
            if constant.is_zero() && power < 0 {
                return Ok(false);
            }
            self.scale = self
                .scale
                .multiply(&constant.power(power, ctx.run())?, ctx.run())?;
            return Ok(true);
        }
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                for &arg in arguments {
                    if !self.factor(ctx, arg, power)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            NodeView::Call {
                function,
                arguments: [base, n],
            } if function == B::Power.id() => {
                let NodeView::Integer(n) = ctx.view(*n)? else {
                    return Ok(false);
                };
                let Some(p) = n.to_i64().and_then(|n| n.checked_mul(power)) else {
                    return Ok(false);
                };
                return self.factor(ctx, *base, p);
            }
            _ => {}
        }
        let Some(degree) = polynomial::degree(ctx, e, &mut IdMap::default())? else {
            return Ok(false);
        };
        if degree == 1 {
            let lambda = ctx.lambda(1, e)?;
            let a = binder::instantiate(ctx, lambda, &[int(ctx, 0)?])?;
            let b = binder::instantiate(ctx, lambda, &[int(ctx, 1)?])?;
            let (Some(a), Some(b)) = (rational(ctx, a)?, rational(ctx, b)?) else {
                return Ok(false);
            };
            let slope = b.subtract(&a, ctx.run())?;
            if slope.is_zero() {
                return Ok(false);
            }
            self.scale = self
                .scale
                .multiply(&slope.power(power, ctx.run())?, ctx.run())?;
            let root = a.negate().divide(&slope, ctx.run())?;
            if let Some((_, count)) = self.affine.iter_mut().find(|(r, _)| *r == root) {
                if count.signum() != power.signum() {
                    return Ok(false);
                } // retain canceled poles
                *count += power;
            } else {
                self.affine.push((root, power));
            }
            return Ok(true);
        }
        if power < 0 {
            return Ok(false);
        }
        if power != 1 {
            return Ok(false);
        }
        self.numerator.push((ctx.lambda(1, e)?, degree));
        Ok(true)
    }
}

fn excludes(ctx: &Ctx<'_>, a: Expr, b: Expr, pole: &Rational) -> Result<bool, Error> {
    if !pole.is_integer() {
        return Ok(true);
    }
    let pole = ctx.rational(pole.clone())?;
    for endpoints in [[pole, a], [b, pole]] {
        if truth(ctx, ctx.construct_builtin(B::Less, &endpoints)?)? == Truth::True {
            return Ok(true);
        }
    }
    Ok(false)
}

struct Pole {
    at: Rational,
    order: i64,
    coefficient: Rational,
}

fn residues(
    ctx: &Ctx<'_>,
    term: Expr,
    a: Expr,
    b: Expr,
    poles: &mut Vec<Pole>,
) -> Result<bool, Error> {
    let Some(f) = Factors::read(ctx, term)? else {
        return Ok(false);
    };
    let mut denominators = Vec::new();
    let mut numerator_degree = 0;
    for (r, power) in &f.affine {
        if *power < 0 {
            if !excludes(ctx, a, b, r)? {
                return Ok(false);
            }
            denominators.push((r, -*power));
        } else {
            numerator_degree += power;
        }
    }
    numerator_degree += f.numerator.iter().map(|(_, d)| i64::from(*d)).sum::<i64>();
    let denominator_degree: i64 = denominators.iter().map(|(_, n)| n).sum();
    if numerator_degree >= denominator_degree {
        return Ok(false);
    }
    let single_monomial_pole = denominators.len() == 1 && numerator_degree == 0;
    if !single_monomial_pole && denominators.iter().any(|(_, order)| *order != 1) {
        return Ok(false);
    }
    let run = ctx.run();
    for (r, order) in denominators {
        let point = ctx.rational(r.clone())?;
        let mut coefficient = f.scale.clone();
        for (lambda, _) in &f.numerator {
            let Some(value) = rational(ctx, binder::instantiate(ctx, *lambda, &[point])?)? else {
                return Ok(false);
            };
            coefficient = coefficient.multiply(&value, run)?;
        }
        for (other, power) in &f.affine {
            if other != r {
                coefficient =
                    coefficient.multiply(&r.subtract(other, run)?.power(*power, run)?, run)?;
            }
        }
        poles.push(Pole {
            at: r.clone(),
            order,
            coefficient,
        });
    }
    Ok(true)
}

struct Orbit {
    base: Rational,
    order: i64,
    terms: std::collections::BTreeMap<i64, Rational>,
}

pub(super) fn sum(ctx: &Ctx<'_>, lambda: Expr, a: Expr, b: Expr) -> Result<Option<Expr>, Error> {
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let mut poles = Vec::new();
    match ctx.view(body)? {
        NodeView::Call {
            function,
            arguments,
        } if function == B::Add.id() => {
            for &term in arguments {
                if !residues(ctx, term, a, b, &mut poles)? {
                    return Ok(None);
                }
            }
        }
        _ => {
            if !residues(ctx, body, a, b, &mut poles)? {
                return Ok(None);
            }
        }
    }
    let mut orbits: Vec<Orbit> = Vec::new();
    let run = ctx.run();
    'pole: for p in poles {
        for orbit in &mut orbits {
            if orbit.order != p.order {
                continue;
            }
            let offset = p.at.subtract(&orbit.base, run)?;
            if !offset.is_integer() {
                continue;
            }
            let Some(offset) = offset
                .numerator()
                .to_i64()
                .filter(|n| n.unsigned_abs() <= MAX_SPAN as u64)
            else {
                return Ok(None);
            };
            if let Some(prev) = orbit.terms.get_mut(&offset) {
                *prev = prev.add(&p.coefficient, run)?;
            } else {
                orbit.terms.insert(offset, p.coefficient);
            }
            continue 'pole;
        }
        orbits.push(Orbit {
            base: p.at,
            order: p.order,
            terms: [(0, p.coefficient)].into(),
        });
    }
    let upper = ctx.add(b, int(ctx, 1)?)?;
    let mut result = int(ctx, 0)?;
    for orbit in orbits {
        let (&start, _) = orbit.terms.first_key_value().expect("nonempty pole orbit");
        let (&end, _) = orbit.terms.last_key_value().expect("nonempty pole orbit");
        let mut coefficient = Rational::ZERO;
        for offset in start..=end {
            ctx.check()?;
            if !coefficient.is_zero() {
                let pole = orbit
                    .base
                    .add(&Rational::from_integer(Integer::from_i64(offset)), run)?;
                // Sufficient: G has no poles anywhere along the telescoping
                // path, including the two endpoint evaluations.
                if !excludes(ctx, a, upper, &pole)? {
                    return Ok(None);
                }
                let r = ctx.rational(pole)?;
                let n = int(ctx, -orbit.order)?;
                let difference = sub(
                    ctx,
                    ctx.power(sub(ctx, upper, r)?, n)?,
                    ctx.power(sub(ctx, a, r)?, n)?,
                )?;
                result = ctx.add(
                    result,
                    ctx.multiply(ctx.rational(coefficient.clone())?, difference)?,
                )?;
            }
            if let Some(term) = orbit.terms.get(&offset) {
                coefficient = coefficient.add(term, run)?;
            }
        }
        if !coefficient.is_zero() {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

pub(super) fn product(
    ctx: &Ctx<'_>,
    lambda: Expr,
    a: Expr,
    b: Expr,
) -> Result<Option<Expr>, Error> {
    let Some(factorial) = ctx.registry().function("factorial") else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let Some(f) = Factors::read(ctx, body)? else {
        return Ok(None);
    };
    if !f.numerator.is_empty() {
        return Ok(None);
    }
    let one = int(ctx, 1)?;
    let count = ctx.add(sub(ctx, b, a)?, one)?;
    let mut value = ctx.power(ctx.rational(f.scale)?, count)?;
    for (root, power) in f.affine {
        if !root.is_integer() {
            return Ok(None);
        }
        let root = ctx.rational(root)?;
        if truth(ctx, ctx.construct_builtin(B::Less, &[root, a])?)? != Truth::True {
            return Ok(None);
        }
        let upper = ctx.construct(factorial, &[sub(ctx, b, root)?])?;
        let lower = ctx.construct(factorial, &[sub(ctx, sub(ctx, a, root)?, one)?])?;
        value = ctx.multiply(value, ctx.power(div(ctx, upper, lower)?, int(ctx, power)?)?)?;
    }
    Ok(Some(value))
}
