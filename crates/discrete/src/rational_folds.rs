//! Rational folds with exposed affine factors. For sums, partial fractions
//! along integer-shift orbits detect an antidifference, rather than matching
//! a telescoping template. For products each affine factor contributes a
//! rising factorial (written using the registered factorial head).

use verin_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, IdMap, Integer, NodeView, Rational, Truth,
};

use super::{binder, div, geometric::one, int, neg, polynomial, rational, sub, truth};

mod product_normal;
mod series;
pub(super) fn infinite_sum(ctx: &Ctx<'_>, lambda: Expr, a: Expr) -> Result<Option<Expr>, Error> {
    series::sum(ctx, lambda, a)
}

mod taylor;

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

    fn root(&mut self, root: Rational, power: i64) -> bool {
        if let Some((_, count)) = self.affine.iter_mut().find(|(r, _)| *r == root) {
            if count.signum() != power.signum() {
                return false; // retain canceled poles
            }
            *count += power;
        } else {
            self.affine.push((root, power));
        }
        true
    }

    fn quadratic(&mut self, ctx: &Ctx<'_>, lambda: Expr, power: i64) -> Result<bool, Error> {
        let at = |n| rational(ctx, binder::instantiate(ctx, lambda, &[int(ctx, n)?])?);
        let (Some(a), Some(b), Some(c)) = (at(0)?, at(1)?, at(-1)?) else {
            return Ok(false);
        };
        // Three exact values determine the coefficients of a proved quadratic.
        let run = ctx.run();
        let two = Rational::from_integer(Integer::from_i64(2));
        let lead = b.add(&c, run)?.divide(&two, run)?.subtract(&a, run)?;
        let linear = b.subtract(&a, run)?.subtract(&lead, run)?;
        self.quadratic_coefficients(ctx, a, linear, lead, power)
    }

    fn quadratic_coefficients(
        &mut self,
        ctx: &Ctx<'_>,
        constant: Rational,
        linear: Rational,
        lead: Rational,
        power: i64,
    ) -> Result<bool, Error> {
        if lead.is_zero() {
            return Ok(false);
        }
        let run = ctx.run();
        let two = Rational::from_integer(Integer::from_i64(2));
        let disc = linear.power(2, run)?.subtract(
            &two.power(2, run)?
                .multiply(&constant, run)?
                .multiply(&lead, run)?,
            run,
        )?;
        if disc.signum() < 0 {
            return Ok(false);
        }
        let root = ctx.power(
            ctx.rational(disc.clone())?,
            ctx.rational(two.reciprocal()?)?,
        )?;
        let Some(root) = rational(ctx, root)? else {
            return Ok(false);
        };
        if root.power(2, run)? != disc {
            return Ok(false);
        }
        let denom = two.multiply(&lead, run)?;
        self.scale = self.scale.multiply(&lead.power(power, run)?, run)?;
        let minus = linear.negate();
        Ok(
            self.root(minus.add(&root, run)?.divide(&denom, run)?, power)
                && self.root(minus.subtract(&root, run)?.divide(&denom, run)?, power),
        )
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
            return Ok(self.root(root, power));
        }
        if power < 0 {
            return if degree == 2 {
                self.quadratic(ctx, ctx.lambda(1, e)?, power)
            } else {
                Ok(false)
            };
        }
        if power != 1 {
            return Ok(false);
        }
        self.numerator.push((ctx.lambda(1, e)?, degree));
        Ok(true)
    }
}

fn excludes(ctx: &Ctx<'_>, a: Expr, b: Option<Expr>, pole: &Rational) -> Result<bool, Error> {
    if !pole.is_integer() {
        return Ok(true);
    }
    let pole = ctx.rational(pole.clone())?;
    if truth(ctx, ctx.construct_builtin(B::Less, &[pole, a])?)? == Truth::True {
        return Ok(true);
    }
    if let Some(b) = b {
        return Ok(truth(ctx, ctx.construct_builtin(B::Less, &[b, pole])?)? == Truth::True);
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
    b: Option<Expr>,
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
    let run = ctx.run();
    for (r, order) in denominators {
        if order > 1 && !single_monomial_pole {
            if !taylor::repeated(ctx, &f, r, order, poles)? {
                return Ok(false);
            }
            continue;
        }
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
    let Some(poles) = partial_fractions(ctx, lambda, a, Some(b))? else {
        return Ok(None);
    };
    telescoping(ctx, &poles, a, Some(b))
}

fn partial_fractions(
    ctx: &Ctx<'_>,
    lambda: Expr,
    a: Expr,
    b: Option<Expr>,
) -> Result<Option<Vec<Pole>>, Error> {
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
    Ok(Some(poles))
}

fn telescoping(
    ctx: &Ctx<'_>,
    poles: &[Pole],
    a: Expr,
    b: Option<Expr>,
) -> Result<Option<Expr>, Error> {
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
                orbit.terms.insert(offset, p.coefficient.clone());
            }
            continue 'pole;
        }
        orbits.push(Orbit {
            base: p.at.clone(),
            order: p.order,
            terms: [(0, p.coefficient.clone())].into(),
        });
    }
    let upper = b.map(|b| ctx.add(b, int(ctx, 1)?)).transpose()?;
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
                // The upper boundary has a strictly negative power.
                let end = match upper {
                    Some(upper) => ctx.power(sub(ctx, upper, r)?, n)?,
                    None => int(ctx, 0)?,
                };
                let difference = sub(ctx, end, ctx.power(sub(ctx, a, r)?, n)?)?;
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
    let Some(f) = product_normal::read(ctx, body)? else {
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

/// The product through N is a quotient of gamma functions. After shifting
/// past the roots all affine factors are positive, so both the sign and the
/// asymptotic magnitude are known. Stirling's ratio theorem gives N^d,
/// d = -sum(power * root), when the degree and scale balance.
pub(super) fn infinite_product(
    ctx: &Ctx<'_>,
    lambda: Expr,
    a: Expr,
    problem: Expr,
) -> Result<Option<Expr>, Error> {
    let Some(start) = rational(ctx, a)?.filter(Rational::is_integer) else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(lambda)? else {
        return Ok(None);
    };
    let Some(f) = product_normal::read(ctx, body)? else {
        return Ok(None);
    };
    if !f.numerator.is_empty() {
        return Ok(None);
    }
    for (root, power) in &f.affine {
        if *power < 0 && !excludes(ctx, a, None, root)? {
            return Ok(None);
        }
    }
    if f.scale.is_zero() {
        return int(ctx, 0).map(Some);
    }
    for (root, power) in &f.affine {
        if *power > 0 && !excludes(ctx, a, None, root)? {
            return int(ctx, 0).map(Some);
        }
    }

    let run = ctx.run();
    let unit = one();
    let mut bound = start;
    let mut prefix = unit.clone();
    let mut shifts = Vec::with_capacity(f.affine.len());
    for n in 0..=MAX_SPAN {
        ctx.check()?;
        shifts.clear();
        for (root, _) in &f.affine {
            shifts.push(bound.subtract(root, run)?);
        }
        if shifts.iter().all(|q| q.signum() > 0) {
            break;
        }
        if n == MAX_SPAN {
            return Ok(None);
        }
        prefix = prefix.multiply(&f.scale, run)?;
        for (shift, (_, power)) in shifts.iter().zip(&f.affine) {
            prefix = prefix.multiply(&shift.power(*power, run)?, run)?;
        }
        bound = bound.add(&unit, run)?;
    }

    let degree: i64 = f.affine.iter().map(|(_, p)| *p).sum();
    let mut growth = degree.signum();
    if growth == 0 {
        growth = i64::from(f.scale.abs().subtract(&unit, run)?.signum());
    }
    if growth == 0 {
        let mut order = Rational::ZERO;
        for (root, power) in &f.affine {
            let p = Rational::from_integer(Integer::from_i64(*power));
            order = order.subtract(&root.multiply(&p, run)?, run)?;
        }
        growth = i64::from(order.signum());
    }
    if growth < 0 {
        return int(ctx, 0).map(Some);
    }
    if growth > 0 {
        let pos = ctx.construct_builtin(B::Infinity, &[])?;
        let neg = ctx.construct_builtin(B::NegativeInfinity, &[])?;
        if f.scale.signum() < 0 {
            return super::geometric::oscillation(ctx, problem, neg, pos).map(Some);
        }
        return Ok(Some(if prefix.signum() < 0 { neg } else { pos }));
    }
    let Some(gamma) = ctx.registry().function("gamma_function") else {
        return Ok(None);
    };
    let prefix_sign = prefix.signum();
    let mut value = ctx.rational(prefix)?;
    for (shift, (_, power)) in shifts.into_iter().zip(f.affine) {
        let factor = ctx.construct(gamma, &[ctx.rational(shift)?])?;
        value = ctx.multiply(value, ctx.power(factor, int(ctx, -power)?)?)?;
    }
    if f.scale.signum() < 0 {
        let flips = neg(ctx, value)?;
        let (low, high) = if prefix_sign > 0 {
            (flips, value)
        } else {
            (value, flips)
        };
        return super::geometric::oscillation(ctx, problem, low, high).map(Some);
    }
    Ok(Some(value))
}
