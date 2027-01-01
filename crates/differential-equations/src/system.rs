//! Linear systems `y' = A y + g(x)` with a constant matrix.

use verin_kernel::{Error, Expr};

use crate::build;
use crate::check::{self, Vanishing};
use crate::constant_system::{SystemSolution, characteristic_polynomial, solutions};
use crate::field::{Field, FunctionField, ParameterField};
use crate::linear::characteristic::{Mode, cases, factors};
use crate::linear::variation;
use crate::pieces;
use crate::polynomial::Polynomial;
use crate::problem::{Outcome, Solver};
use crate::reading::{self, Constant, Reader};

/// `yᵢ' = Σⱼ matrix[i][j] yⱼ + right[i]`, the matrix free of `x`.
#[derive(Clone, Debug)]
pub struct LinearSystem {
    pub x: Expr,
    pub matrix: Vec<Vec<Expr>>,
    pub right: Vec<Expr>,
    pub real: bool,
}

/// `yᵢ = values[i]`, which holds where the conditions hold and the `nonzero`
/// expressions do not vanish.
#[derive(Clone, Debug)]
pub struct SystemFamily {
    pub values: Vec<Expr>,
    pub constants: Vec<Expr>,
    pub conditions: Vec<Expr>,
    pub nonzero: Vec<Expr>,
    /// It has as many independent constants as unknowns, and with them
    /// every solution on an interval where all this holds.
    pub is_general: bool,
}

pub(crate) type Families = Result<Vec<SystemFamily>, Outcome>;

/// Solves the system without the guards of its entries, which become
/// conditions of the families.
pub(crate) fn without_guards(
    solver: &Solver<'_, '_>,
    system: &LinearSystem,
    method: fn(&Solver<'_, '_>, &LinearSystem) -> Result<Families, Error>,
) -> Result<Families, Error> {
    let ctx = solver.ctx;
    let mut guards = Vec::new();
    let mut plain = system.clone();
    for entry in plain.matrix.iter_mut().flatten().chain(&mut plain.right) {
        *entry = build::unguard(ctx, *entry, &mut guards)?;
    }
    let mut found = method(solver, &plain)?;
    for family in found.iter_mut().flatten() {
        for &guard in &guards {
            build::add_condition(ctx, &mut family.conditions, guard)?;
        }
    }
    Ok(found)
}

/// The general solution, in one family for each sign of a discriminant
/// that is not known.
pub fn solve(solver: &Solver<'_, '_>, system: &LinearSystem) -> Result<Families, Error> {
    without_guards(solver, system, solve_plain)
}

fn solve_plain(solver: &Solver<'_, '_>, system: &LinearSystem) -> Result<Families, Error> {
    let ctx = solver.ctx;
    let n = system.matrix.len();
    if n == 0 || system.right.len() != n || system.matrix.iter().any(|row| row.len() != n) {
        return Err(crate::internal("the matrix of a system is not square"));
    }
    let entries: Vec<Expr> = system.matrix.iter().flatten().copied().collect();
    for entry in &entries {
        if build::mentions(ctx, *entry, system.x)? {
            return Ok(Err(Outcome::NotApplicable));
        }
    }
    let Some(parameters) = reading::parameters(ctx, system.x, &entries)? else {
        return Ok(Err(Outcome::NotApplicable));
    };
    let k = ParameterField::new(ctx, parameters.expressions.len());
    k.recording.set(true);
    let f = FunctionField::new(&k);
    let reader = Reader::new(&f, system.x, &parameters)?;
    let real = system.real && reader.real;
    let mut matrix = Vec::with_capacity(n);
    for row in &system.matrix {
        let mut values = Vec::with_capacity(n);
        for entry in row {
            let value = reader.read(*entry)?;
            values.push(
                f.constant_value(&value)
                    .ok_or_else(|| crate::internal("a constant depends on x"))?,
            );
        }
        matrix.push(values);
    }
    let characteristic = characteristic_polynomial(&k, &matrix)?;
    let factors = factors(&reader, &characteristic)?;
    let found = solutions(&k, &matrix, &factors)?;
    let Some(cases) = cases(solver, &reader, &characteristic, real)? else {
        return Ok(Err(Outcome::NotFound(
            "an eigenvalue has no formula in radicals, or no real one",
        )));
    };
    let recorded = reader.recorded()?;
    let mut families = Vec::new();
    for case in cases {
        // columns[c][i]: entry i of solution c.
        let mut columns: Vec<Vec<Expr>> = Vec::new();
        for mode in &case.modes {
            for solution in found.iter().filter(|s| s.factor == mode.factor) {
                columns.extend(vectors(solver, &reader, system.x, mode, solution)?);
            }
        }
        if columns.len() != n {
            return Err(crate::internal("a system has too few solutions"));
        }
        let mut constants = Vec::with_capacity(n);
        let mut values: Vec<Vec<Expr>> = vec![Vec::new(); n];
        for column in &columns {
            let constant = solver.symbol(real)?;
            constants.push(constant);
            for (terms, entry) in values.iter_mut().zip(column) {
                terms.push(build::multiply(ctx, &[constant, *entry])?);
            }
        }
        let mut homogeneous = true;
        for right in &system.right {
            homogeneous = homogeneous && build::is_zero(ctx, *right)?;
        }
        let parts = if homogeneous {
            vec![variation::IntegralCase {
                integrals: Vec::new(),
                conditions: Vec::new(),
            }]
        } else {
            let rows: Vec<Vec<Expr>> = (0..n)
                .map(|row| columns.iter().map(|column| column[row]).collect())
                .collect();
            let Some(integrals) = variation::integrals(solver, system.x, &rows, &system.right)?
            else {
                return Ok(Err(Outcome::NotFound("the parameters were not varied")));
            };
            variation::cases(solver, system.x, &integrals)?
        };
        for part in parts {
            let mut values = values.clone();
            for (column, integral) in columns.iter().zip(&part.integrals) {
                for (terms, entry) in values.iter_mut().zip(column) {
                    terms.push(build::multiply(ctx, &[*integral, *entry])?);
                }
            }
            let values = values
                .iter()
                .map(|terms| build::add(ctx, terms))
                .collect::<Result<Vec<_>, _>>()?;
            let mut nonzero = recorded.clone();
            nonzero.extend(&case.nonzero);
            let mut family = SystemFamily {
                values,
                constants: constants.clone(),
                conditions: case.conditions.clone(),
                nonzero,
                is_general: true,
            };
            for &condition in &part.conditions {
                build::add_condition(ctx, &mut family.conditions, condition)?;
            }
            if !verify(solver, system, &mut family)? {
                return Ok(Err(Outcome::NotProved));
            }
            families.push(family);
        }
    }
    Ok(Ok(families))
}

/// The solutions as expressions: one for a root, two real ones for a pair
/// `a ± ⅈ b`, the real and imaginary parts of the solution for `a + ⅈ b`.
fn vectors(
    solver: &Solver<'_, '_>,
    reader: &Reader<'_, '_, '_, '_>,
    x: Expr,
    mode: &Mode,
    solution: &SystemSolution<Constant>,
) -> Result<Vec<Vec<Expr>>, Error> {
    let ctx = solver.ctx;
    let exponent = build::multiply(ctx, &[mode.rate, x])?;
    let growth = build::exponential(ctx, exponent)?;
    let entries = solution.vectors.first().map_or(0, Vec::len);
    let waves = match mode.frequency {
        None => None,
        Some(frequency) => {
            let phase = build::multiply(ctx, &[frequency, x])?;
            Some((
                frequency,
                build::call(ctx, "cos", &[phase])?,
                build::call(ctx, "sin", &[phase])?,
            ))
        }
    };
    let mut first = Vec::with_capacity(entries);
    let mut second = Vec::with_capacity(entries);
    for entry in 0..entries {
        let (mut real, mut imaginary) = (Vec::new(), Vec::new());
        for (power, vector) in solution.vectors.iter().enumerate() {
            let secular = build::power(ctx, x, power as i64)?;
            let p = &vector[entry];
            match waves {
                None => {
                    let value = at_root(reader, p, mode.rate)?;
                    real.push(build::multiply(ctx, &[secular, value])?);
                }
                Some((frequency, cosine, sine)) => {
                    // p = c + d t at t = a + ⅈ b is u + ⅈ v.
                    let u = at_root(reader, p, mode.rate)?;
                    let d = reader.constant(&p.coefficient(reader.f.constants, 1))?;
                    let v = build::multiply(ctx, &[d, frequency])?;
                    let minus = build::negate(ctx, v)?;
                    for (out, a, b) in [(&mut real, u, minus), (&mut imaginary, v, u)] {
                        let sum = build::add(
                            ctx,
                            &[
                                build::multiply(ctx, &[a, cosine])?,
                                build::multiply(ctx, &[b, sine])?,
                            ],
                        )?;
                        out.push(build::multiply(ctx, &[secular, sum])?);
                    }
                }
            }
        }
        first.push(build::multiply(ctx, &[growth, build::add(ctx, &real)?])?);
        second.push(build::multiply(
            ctx,
            &[growth, build::add(ctx, &imaginary)?],
        )?);
    }
    Ok(if waves.is_some() {
        vec![first, second]
    } else {
        vec![first]
    })
}

fn at_root(
    reader: &Reader<'_, '_, '_, '_>,
    p: &Polynomial<Constant>,
    root: Expr,
) -> Result<Expr, Error> {
    let k = reader.f.constants;
    let ctx = k.ctx;
    let mut terms = Vec::new();
    for (power, c) in p.coefficients().iter().enumerate() {
        if !k.is_zero(c) {
            let c = reader.constant(c)?;
            terms.push(build::multiply(
                ctx,
                &[c, build::power(ctx, root, power as i64)?],
            )?);
        }
    }
    build::add(ctx, &terms)
}

/// Puts the family into every equation of the system; the conditions this
/// needs are added to it.
pub fn verify(
    solver: &Solver<'_, '_>,
    system: &LinearSystem,
    family: &mut SystemFamily,
) -> Result<bool, Error> {
    let ctx = solver.ctx;
    // `a = 0` holds in the system too.
    let mut known = Vec::new();
    for &condition in &family.conditions {
        known.extend(pieces::assignment(solver, condition)?);
    }
    let mut divisors = Vec::new();
    for value in &family.values {
        build::divisors(ctx, *value, &mut divisors)?;
    }
    for divisor in divisors {
        build::add_nonzero(ctx, &mut family.nonzero, divisor)?;
    }
    for (index, value) in family.values.iter().enumerate() {
        let slope = build::derivative(ctx, *value, system.x)?;
        let slope = build::unguard(ctx, slope, &mut family.conditions)?;
        let mut terms = vec![slope, build::negate(ctx, system.right[index])?];
        for (entry, other) in system.matrix[index].iter().zip(&family.values) {
            let product = build::multiply(ctx, &[*entry, *other])?;
            terms.push(build::negate(ctx, product)?);
        }
        let residual = build::add(ctx, &terms)?;
        let Some(residual) = build::substitute(ctx, residual, &known)? else {
            return Ok(false);
        };
        let residual = build::unguard(ctx, residual, &mut family.conditions)?;
        match check::vanishing(ctx, residual) {
            Ok(Vanishing::Under { conditions, .. }) => {
                for condition in conditions {
                    build::add_condition(ctx, &mut family.conditions, condition)?;
                }
            }
            Ok(Vanishing::Unknown) => {
                if !solver.is_zero(residual)? {
                    return Ok(false);
                }
            }
            Err(error) if crate::is_recoverable(&error) => return Ok(false),
            Err(error) => return Err(error),
        }
    }
    Ok(true)
}
