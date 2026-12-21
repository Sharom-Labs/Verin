//! Integer solutions of a rational linear system. Keep an affine lattice,
//! not a rational parametrization filtered for integrality after the fact.

use verin_kernel::{Ctx, Error, Expr, Integer, SymbolOptions};
use verin_number_theory::extended_gcd;

use crate::{
    build, domain,
    operation::Solver,
    polynomial::Polynomial,
    value::{self, Case},
};

mod bounded;
mod congruence;
mod quadratic;

pub(crate) use bounded::solve as solve_bounded;
pub(crate) use congruence::solve as solve_congruences;

pub(crate) fn solve_quadratic(
    solver: &Solver<'_, '_>,
    form: Expr,
    p: &Polynomial,
    xs: [Expr; 2],
) -> Result<Option<Vec<Case>>, Error> {
    quadratic::solve(solver, form, p, xs)
}

pub(crate) fn all_integer(ctx: &Ctx<'_>, xs: &[Expr]) -> Result<bool, Error> {
    for &x in xs {
        if !is_integer(ctx, x)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(crate) fn is_integer(ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
    Ok(
        matches!(domain::of(ctx, x)?, domain::Domain::Other(set) if build::is_call(ctx, set, "Integers")?),
    )
}

struct Row {
    coefficients: Vec<Integer>,
    rhs: Integer,
}

impl Row {
    fn read(ctx: &Ctx<'_>, p: &Polynomial, n: usize, clear: bool) -> Result<Option<Self>, Error> {
        if p.total_degree() > 1 {
            return Ok(None);
        }
        let run = ctx.run();
        let mut scale = Integer::ONE;
        let mut terms = Vec::with_capacity(p.terms.len());
        for (exponents, coefficient) in &p.terms {
            let Some(q) = build::rational_value(ctx, *coefficient)? else {
                return Ok(None);
            };
            if !q.is_integer() {
                if !clear {
                    return Ok(None);
                }
                let gcd = scale.gcd(q.denominator(), run)?;
                scale = scale
                    .divide_floor(&gcd, run)?
                    .0
                    .multiply(q.denominator(), run)?;
            }
            terms.push((exponents.iter().position(|&e| e == 1), q));
        }
        let mut coefficients = vec![Integer::ZERO; n];
        let mut rhs = Integer::ZERO;
        for (column, q) in terms {
            let a = scale
                .divide_floor(q.denominator(), run)?
                .0
                .multiply(q.numerator(), run)?;
            if let Some(column) = column {
                coefficients[column] = a;
            } else {
                rhs = a.negate();
            }
        }
        Ok(Some(Self { coefficients, rhs }))
    }
}

/// `origin + basis * z`, where the basis vectors are stored as columns and
/// each z coordinate ranges independently over all integers.
struct Lattice {
    origin: Vec<Integer>,
    basis: Vec<Vec<Integer>>,
}

impl Lattice {
    fn new(n: usize) -> Self {
        Self {
            origin: vec![Integer::ZERO; n],
            basis: (0..n)
                .map(|i| {
                    let mut b = vec![Integer::ZERO; n];
                    b[i] = Integer::ONE;
                    b
                })
                .collect(),
        }
    }

    fn intersect(&mut self, ctx: &Ctx<'_>, row: &Row) -> Result<bool, Error> {
        let (a, rhs) = self.reduce(ctx, row)?;
        if a.is_zero() {
            return Ok(rhs.is_zero());
        }
        let (fixed, remainder) = rhs.divide_floor(&a, ctx.run())?;
        if !remainder.is_zero() {
            return Ok(false);
        }
        self.shift(ctx, &fixed)?;
        self.basis.remove(0);
        Ok(true)
    }

    /// Transform the equation on the lattice to `a*z₀ = rhs`. The
    /// two-column update is unimodular: its determinant is
    /// (a*s+b*t)/g = 1, so it changes integer coordinates bijectively.
    fn reduce(&mut self, ctx: &Ctx<'_>, row: &Row) -> Result<(Integer, Integer), Error> {
        ctx.check()?;
        let run = ctx.run();
        let rhs = row
            .rhs
            .subtract(&dot(ctx, &row.coefficients, &self.origin)?);
        let mut weights = self
            .basis
            .iter()
            .map(|v| dot(ctx, &row.coefficients, v))
            .collect::<Result<Vec<_>, _>>()?;
        let Some(pivot) = weights.iter().position(|a| !a.is_zero()) else {
            return Ok((Integer::ZERO, rhs));
        };
        weights.swap(0, pivot);
        self.basis.swap(0, pivot);
        let (left, rest) = self
            .basis
            .split_first_mut()
            .expect("a nonzero weight has a column");
        let mut a = weights[0].clone();
        for (b, right) in weights[1..].iter().zip(rest) {
            if b.is_zero() {
                continue;
            }
            let (gcd, s, t) = extended_gcd(&a, b, run)?;
            let ag = a.divide_floor(&gcd, run)?.0;
            let bg = b.negate().divide_floor(&gcd, run)?.0;
            for (u, v) in left.iter_mut().zip(right) {
                let new_left = s.multiply(u, run)?.add(&t.multiply(v, run)?);
                *v = bg.multiply(u, run)?.add(&ag.multiply(v, run)?);
                *u = new_left;
            }
            a = gcd;
        }
        Ok((a, rhs))
    }

    fn shift(&mut self, ctx: &Ctx<'_>, fixed: &Integer) -> Result<(), Error> {
        for (v, u) in self.origin.iter_mut().zip(&self.basis[0]) {
            *v = v.add(&fixed.multiply(u, ctx.run())?);
        }
        Ok(())
    }
}

fn dot(ctx: &Ctx<'_>, a: &[Integer], b: &[Integer]) -> Result<Integer, Error> {
    let mut out = Integer::ZERO;
    for (a, b) in a.iter().zip(b) {
        out = out.add(&a.multiply(b, ctx.run())?);
    }
    Ok(out)
}

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    polys: &[Polynomial],
    xs: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut lattice = Lattice::new(xs.len());
    for p in polys {
        let Some(row) = Row::read(ctx, p, xs.len(), true)? else {
            return Ok(None);
        };
        if !lattice.intersect(ctx, &row)? {
            return Ok(Some(value::always(ctx, value::empty_set(ctx)?)?));
        }
    }
    let integers = build::call(ctx, "Integers", &[])?;
    let free = lattice
        .basis
        .iter()
        .map(|_| solver.integer_parameter(integers))
        .collect::<Result<Vec<_>, _>>()?;
    let mut values = Vec::with_capacity(xs.len());
    for (i, c) in lattice.origin.into_iter().enumerate() {
        let mut terms = vec![ctx.integer(c)?];
        for (v, &symbol) in lattice.basis.iter().zip(&free) {
            if !v[i].is_zero() {
                terms.push(ctx.multiply(ctx.integer(v[i].clone())?, symbol)?);
            }
        }
        values.push(build::add(ctx, &terms)?);
    }
    let substitutions = xs
        .iter()
        .copied()
        .zip(values.iter().copied())
        .collect::<Vec<_>>();
    for &form in forms {
        let Some(at) = build::substitute(ctx, form, &substitutions)? else {
            return Ok(None);
        };
        if !build::is_zero(ctx, build::expand(ctx, at)?)? {
            return Ok(None);
        }
    }
    let element = value::element(ctx, &values)?;
    Ok(Some(value::always(
        ctx,
        value::image_set(ctx, element, &free)?,
    )?))
}

impl Solver<'_, '_> {
    pub(crate) fn integer_parameter(&self, domain: Expr) -> Result<Expr, Error> {
        let index = self.next_integer_parameter.get();
        self.next_integer_parameter.set(index + 1);
        self.ctx.fresh_symbol(
            index,
            SymbolOptions {
                domain: Some(domain),
                ..Default::default()
            },
        )
    }
}
