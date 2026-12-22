//! Equations with fractions: `n/d = 0` is solved as `n = 0`, keeping the
//! solutions where every denominator is decided nonzero. A denominator
//! free of the unknowns says where the equations are defined: `d ≠ 0` is
//! recorded beside the answer (a guard on the solution), not as a case.

use verin_kernel::{BuiltinFunction, Error, Expr, Truth};

use crate::build::{self, mentions};
use crate::operation::Solver;
use crate::polynomial;
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    unknowns: &[Expr],
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut numerators = Vec::with_capacity(forms.len());
    let mut polynomials = Vec::with_capacity(forms.len());
    let mut denominators = Vec::new();
    let mut parameter_denominators = Vec::new();
    for &form in forms {
        if let Some(p) = polynomial::read(ctx, form, unknowns)? {
            numerators.push(form);
            polynomials.push(p);
            continue;
        }
        let fraction = polynomial::fraction(ctx, form)?;
        let Some(p) = polynomial::read(ctx, fraction.numerator, unknowns)? else {
            return Ok(None);
        };
        numerators.push(fraction.numerator);
        polynomials.push(p);
        let mut excluded = vec![fraction.denominator];
        for guard in fraction.guards {
            let Some(&[left, right]) =
                build::builtin_arguments(ctx, guard, BuiltinFunction::NotEqual)?
            else {
                return Ok(None);
            };
            excluded.push(build::subtract(ctx, left, right)?);
        }
        for d in excluded {
            if polynomial::read(ctx, d, unknowns)?.is_none() {
                return Ok(None);
            }
            if mentions(ctx, d, unknowns)? {
                if !denominators.contains(&d) {
                    denominators.push(d);
                }
            } else if let Some(number) = build::rational_value(ctx, d)? {
                if number.is_zero() {
                    return Ok(None);
                }
            } else {
                parameter_denominators.push(d);
            }
        }
    }
    let inner = solver.solve_polynomials(&numerators, &polynomials, unknowns, depth)?;
    let zero = build::integer(ctx, 0)?;
    let mut cases = Vec::with_capacity(inner.len());
    for case in inner {
        let set = match value::finite_members(ctx, case.set)? {
            Some(members) => {
                let mut kept = Vec::new();
                let mut undecided = false;
                for member in members {
                    match nonzero_at(solver, &denominators, unknowns, member)? {
                        Truth::True => kept.push(member),
                        Truth::False => {}
                        Truth::Unknown | Truth::UnknownWith(_) => undecided = true,
                    }
                }
                if undecided {
                    solver.unsolved_set(forms, unknowns)?
                } else {
                    value::finite_set(ctx, &kept)?
                }
            }
            None if denominators.is_empty() && !value::is_unsolved(ctx, case.set)? => case.set,
            None => solver.unsolved_set(forms, unknowns)?,
        };
        cases.push(Case {
            condition: case.condition,
            set,
        });
    }
    for &d in &parameter_denominators {
        let condition = build::not_equal(ctx, d, zero)?;
        let mut definedness = solver.definedness.borrow_mut();
        if !definedness.contains(&condition) {
            definedness.push(condition);
        }
    }
    Ok(Some(cases))
}

fn nonzero_at(
    solver: &Solver<'_, '_>,
    denominators: &[Expr],
    unknowns: &[Expr],
    element: Expr,
) -> Result<Truth, Error> {
    let ctx = solver.ctx;
    let values = value::element_values(ctx, element, unknowns.len())?;
    let replacements: Vec<(Expr, Expr)> = unknowns.iter().copied().zip(values).collect();
    let mut result = Truth::True;
    for &d in denominators {
        let Some(at) = build::substitute(ctx, d, &replacements)? else {
            return Ok(Truth::False);
        };
        let at = build::expand(ctx, at)?;
        match build::algebraic_zero(ctx, at)? {
            Truth::False => {}
            Truth::True => return Ok(Truth::False),
            Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
        }
    }
    Ok(result)
}
