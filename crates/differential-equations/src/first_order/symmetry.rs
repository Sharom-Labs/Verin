//! Lie point symmetries `ξ ∂/∂x + η ∂/∂y` of `y' = ω(x, y)`, by an ansatz.
//!
//! The condition on `ξ` and `η`,
//!
//! `η_x + (η_y - ξ_x) ω - ξ_y ω² - ξ ω_x - η ω_y = 0`,
//!
//! is linear in them. With polynomials of bounded degree for both it is a
//! linear system for their coefficients, over the rational functions of the
//! parameters. A symmetry with `η ≠ ξ ω` gives the integrating factor
//! `1/(η - ξ ω)` of `dy - ω dx`, and two of them give the solution without
//! an integral: the ratio of two integrating factors is constant on each
//! solution.

use verin_kernel::{Error, Expr, Integer};
use verin_polynomials::{Monomial, MultivariateIntegerPolynomial as Polynomial};

use super::{Branch, exact, not_applicable, not_found};
use crate::build;
use crate::check::atoms::{AtomReader, Atoms};
use crate::check::identity::Relations;
use crate::field::{Field, ParameterField, ParameterFraction};
use crate::linear_algebra;
use crate::problem::{Found, Method, Solver};
use crate::reading::polynomial_expression;

/// The highest total degree of the ansatz.
const DEGREE: u32 = 2;
/// The most terms of one entry of the linear system.
const TERMS: usize = 4_000;

#[derive(Clone, Copy, Debug)]
pub struct Infinitesimal {
    pub xi: Expr,
    pub eta: Expr,
}

/// The symmetries of `y' = slope` with polynomial `ξ` and `η` of total
/// degree at most `degree`, without those that are zero on every solution
/// (`η = ξ ω`).
pub fn infinitesimals(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    degree: u32,
) -> Result<Vec<Infinitesimal>, Error> {
    let ctx = solver.ctx;
    let (x, y, slope) = (branch.x(), branch.y(), branch.slope);
    let mut guards = Vec::new();
    let by_x = build::derivative(ctx, slope, x)?;
    let by_x = build::unguard(ctx, by_x, &mut guards)?;
    let by_y = build::derivative(ctx, slope, y)?;
    let by_y = build::unguard(ctx, by_y, &mut guards)?;
    let mut atoms = Atoms::new(ctx)?;
    for e in [x, y, slope, by_x, by_y] {
        atoms.collect(ctx, e)?;
    }
    let k = ParameterField::new(ctx, atoms.atoms.len());
    let reader = AtomReader {
        k: &k,
        atoms: &atoms,
    };
    let relations = Relations::new(&reader, &[])?;
    let read = |e: Expr| relations.reduce(&reader.read(e)?);
    let (slope_value, by_x, by_y) = (read(slope)?, read(by_x)?, read(by_y)?);
    let (px, py) = (read(x)?, read(y)?);

    // One column for each monomial in ξ and in η.
    let mut monomials = Vec::new();
    for total in 0..=degree {
        for i in 0..=total {
            monomials.push((total - i, i));
        }
    }
    let monomial = |i: u32, j: u32| -> Result<ParameterFraction, Error> {
        let mut value = k.one();
        for (base, count) in [(&px, i), (&py, j)] {
            for _ in 0..count {
                value = k.multiply(&value, base)?;
            }
        }
        Ok(value)
    };
    // ∂/∂x and ∂/∂y of xⁱ yʲ.
    let slopes = |i: u32, j: u32| -> Result<(ParameterFraction, ParameterFraction), Error> {
        let along = if i == 0 {
            k.zero()
        } else {
            k.multiply(&k.integer(i64::from(i))?, &monomial(i - 1, j)?)?
        };
        let across = if j == 0 {
            k.zero()
        } else {
            k.multiply(&k.integer(i64::from(j))?, &monomial(i, j - 1)?)?
        };
        Ok((along, across))
    };
    let mut columns = Vec::new();
    for &(i, j) in &monomials {
        k.check()?;
        let value = monomial(i, j)?;
        let (along, across) = slopes(i, j)?;
        // ξ = value: -ξ_x ω - ξ_y ω² - ξ ω_x
        let inner = k.add(&along, &k.multiply(&across, &slope_value)?)?;
        let sum = k.add(
            &k.multiply(&inner, &slope_value)?,
            &k.multiply(&value, &by_x)?,
        )?;
        columns.push(relations.reduce(&k.negate(&sum)?)?);
    }
    for &(i, j) in &monomials {
        k.check()?;
        let value = monomial(i, j)?;
        let (along, across) = slopes(i, j)?;
        // η = value: η_x + η_y ω - η ω_y
        let sum = k.add(&along, &k.multiply(&across, &slope_value)?)?;
        let sum = k.subtract(&sum, &k.multiply(&value, &by_y)?)?;
        columns.push(relations.reduce(&sum)?);
    }

    let mut moving = Vec::with_capacity(atoms.atoms.len());
    for position in 0..atoms.atoms.len() {
        let e = atoms.expression(ctx, position)?;
        moving.push(build::mentions(ctx, e, x)? || build::mentions(ctx, e, y)?);
    }
    let Some(rows) = equations(&k, &columns, &moving)? else {
        return Ok(Vec::new());
    };
    let plain = (0..atoms.atoms.len())
        .map(|position| atoms.expression(ctx, position))
        .collect::<Result<Vec<_>, _>>()?;
    let mut found = Vec::new();
    for vector in linear_algebra::null_space(&k, rows, columns.len())? {
        let combine = |part: &[ParameterFraction]| -> Result<Expr, Error> {
            let mut terms = Vec::new();
            for (c, (i, j)) in part.iter().zip(&monomials) {
                if k.is_zero(c) {
                    continue;
                }
                let above = polynomial_expression(ctx, &plain, &c.numerator)?;
                let below = polynomial_expression(ctx, &plain, &c.denominator)?;
                terms.push(build::multiply(
                    ctx,
                    &[
                        build::divide(ctx, above, below)?,
                        build::power(ctx, x, i64::from(*i))?,
                        build::power(ctx, y, i64::from(*j))?,
                    ],
                )?);
            }
            build::add(ctx, &terms)
        };
        let (left, right) = vector.split_at(monomials.len());
        let candidate = Infinitesimal {
            xi: combine(left)?,
            eta: combine(right)?,
        };
        if !solver.is_zero(characteristic(solver, branch, candidate)?)? {
            found.push(candidate);
        }
    }
    Ok(found)
}

type Terms = Vec<(Monomial, Integer)>;

/// The linear equations for the coefficients: the numerators over one
/// denominator, a row for each monomial in the moving atoms.
fn equations(
    k: &ParameterField<'_, '_>,
    columns: &[ParameterFraction],
    moving: &[bool],
) -> Result<Option<Vec<Vec<ParameterFraction>>>, Error> {
    let run = k.ctx.run();
    let mut common = k.one().denominator;
    for column in columns {
        let (_, _, cofactor) = common
            .gcd(&column.denominator, run)
            .map_err(crate::polynomial_error)?;
        common = common
            .multiply(&cofactor, run)
            .map_err(crate::polynomial_error)?;
    }
    let scale = k.polynomial_fraction(common, k.one().denominator)?;
    let mut keys: Vec<Vec<u32>> = Vec::new();
    let mut rows: Vec<Vec<ParameterFraction>> = Vec::new();
    for (position, column) in columns.iter().enumerate() {
        let cleared = k.multiply(column, &scale)?;
        if cleared.numerator.terms().len() > TERMS {
            return Ok(None);
        }
        let mut groups: Vec<(Vec<u32>, Terms)> = Vec::new();
        for (monomial, coefficient) in cleared.numerator.terms() {
            let mut key = Vec::new();
            let mut rest = monomial.clone();
            for (atom, moves) in moving.iter().enumerate() {
                if *moves {
                    key.push(monomial.exponents()[atom]);
                    rest = rest.with_exponent(atom, 0);
                }
            }
            let entry = (rest, coefficient.clone());
            match groups.iter_mut().find(|(known, _)| *known == key) {
                Some((_, terms)) => terms.push(entry),
                None => groups.push((key, vec![entry])),
            }
        }
        for (key, terms) in groups {
            let p = Polynomial::new(k.count, cleared.numerator.order(), terms)
                .map_err(crate::polynomial_error)?;
            let value = k.polynomial_fraction(p, k.one().denominator)?;
            let row = match keys.iter().position(|known| *known == key) {
                Some(row) => row,
                None => {
                    keys.push(key);
                    rows.push(vec![k.zero(); columns.len()]);
                    rows.len() - 1
                }
            };
            rows[row][position] = value;
        }
    }
    Ok(Some(rows))
}

/// `η - ξ ω`.
fn characteristic(
    solver: &Solver<'_, '_>,
    branch: &Branch<'_>,
    symmetry: Infinitesimal,
) -> Result<Expr, Error> {
    let ctx = solver.ctx;
    let along = build::multiply(ctx, &[symmetry.xi, branch.slope])?;
    build::subtract(ctx, symmetry.eta, along)
}

pub(super) fn symmetry(solver: &Solver<'_, '_>, branch: &Branch<'_>) -> Result<Found, Error> {
    let ctx = solver.ctx;
    let (x, y) = (branch.x(), branch.y());
    let found = infinitesimals(solver, branch, DEGREE)?;
    if found.is_empty() {
        return not_applicable();
    }
    let characteristics = found
        .iter()
        .map(|symmetry| characteristic(solver, branch, *symmetry))
        .collect::<Result<Vec<_>, _>>()?;
    let mut guards = Vec::new();
    for other in &characteristics[1..] {
        let ratio = build::divide(ctx, characteristics[0], *other)?;
        let ratio = solver.services.simplify(ctx, ratio)?;
        let ratio = build::unguard(ctx, ratio, &mut guards)?;
        if build::mentions(ctx, ratio, x)? || build::mentions(ctx, ratio, y)? {
            return exact::level_sets(solver, branch, ratio, vec![*other], Method::Symmetry);
        }
    }
    for characteristic in characteristics {
        let simplify = |e: Expr| -> Result<Expr, Error> {
            let mut guards = Vec::new();
            build::unguard(ctx, solver.services.simplify(ctx, e)?, &mut guards)
        };
        let n = simplify(build::power(ctx, characteristic, -1)?)?;
        let m = build::negate(ctx, build::divide(ctx, branch.slope, characteristic)?)?;
        if let Some(potential) = exact::potential(solver, branch, simplify(m)?, n)? {
            return exact::level_sets(
                solver,
                branch,
                potential,
                vec![characteristic],
                Method::Symmetry,
            );
        }
    }
    not_found("a symmetry is known, and the integral it leads to is not")
}
