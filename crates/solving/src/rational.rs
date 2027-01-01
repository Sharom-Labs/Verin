//! Equations with fractions: `n/d = 0` is solved as `n = 0`, keeping the
//! solutions where every denominator is decided nonzero. A denominator
//! free of the unknowns says where the equations are defined: `d ≠ 0` is
//! recorded beside the answer (a guard on the solution), not as a case.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, Truth};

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
    if let ([p], &[x]) = (polynomials.as_slice(), unknowns)
        && let Some(cases) = affine_fraction(ctx, p, x, &denominators)?
    {
        record_denominators(solver, &parameter_denominators)?;
        return Ok(Some(cases));
    }
    // A numerator can lose every unknown to its denominator: `1/(x·y) = 0`
    // leaves `1 = 0`, and `a/x = 0` leaves a condition on `a`. Such an
    // equation belongs to no block of unknowns, so it is decided first.
    let mut constant = false;
    if forms.len() > 1 {
        for &numerator in &numerators {
            constant |= !mentions(ctx, numerator, unknowns)?;
        }
    }
    let inner = if constant {
        solver.solve(&numerators, unknowns, depth)?
    } else {
        solver.solve_polynomials(&numerators, &polynomials, unknowns, depth)?
    };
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
    record_denominators(solver, &parameter_denominators)?;
    Ok(Some(cases))
}

fn record_denominators(solver: &Solver<'_, '_>, denominators: &[Expr]) -> Result<(), Error> {
    let ctx = solver.ctx;
    let zero = build::integer(ctx, 0)?;
    for &denominator in denominators {
        let condition = build::not_equal(ctx, denominator, zero)?;
        let mut definedness = solver.definedness.borrow_mut();
        if !definedness.contains(&condition) {
            definedness.push(condition);
        }
    }
    Ok(())
}

/// When `a*x+b=0` and `a≠0`, the candidate's affine denominator
/// `c*x+d` is nonzero iff `d*a-c*b≠0`. Test that numerator before
/// constructing the root, so the pole condition does not depend on a
/// quotient. If `a=b=0`, the answer is the whole original domain.
fn affine_fraction(
    ctx: &Ctx<'_>,
    numerator: &polynomial::Polynomial,
    x: Expr,
    denominators: &[Expr],
) -> Result<Option<Vec<Case>>, Error> {
    use BuiltinFunction as F;
    if denominators.is_empty()
        || numerator.total_degree() != 1
        || numerator.is_rational(ctx)?
        || crate::domain::of(ctx, x)? != crate::domain::Domain::Complexes
    {
        return Ok(None);
    }
    let a = numerator.coefficient(ctx, &[1])?;
    let b = numerator.coefficient(ctx, &[0])?;
    let mut coefficients = vec![a, b];
    let mut on_root = Vec::new();
    let mut on_domain = Vec::new();
    let zero = build::integer(ctx, 0)?;
    for &denominator in denominators {
        let Some(p) = polynomial::read(ctx, denominator, &[x])? else {
            return Ok(None);
        };
        if p.total_degree() != 1 {
            return Ok(None);
        }
        let c = p.coefficient(ctx, &[1])?;
        let d = p.coefficient(ctx, &[0])?;
        coefficients.extend([c, d]);
        let at_root = build::expand(
            ctx,
            build::subtract(
                ctx,
                build::multiply(ctx, &[d, a])?,
                build::multiply(ctx, &[c, b])?,
            )?,
        )?;
        on_root.push(build::not_equal(ctx, at_root, zero)?);
        on_domain.push(build::not_equal(ctx, denominator, zero)?);
    }
    for coefficient in &coefficients {
        if !ctx.facts(*coefficient)?.is_finite_scalar() {
            return Ok(None);
        }
    }
    if !verin_core_functions::generator_guards(ctx, &coefficients, &[])?.is_empty() {
        return Ok(None);
    }
    let invertible = build::not_equal(ctx, a, zero)?;
    let degenerate = build::equal(ctx, a, zero)?;
    let constant_zero = build::equal(ctx, b, zero)?;
    let constant_nonzero = build::not_equal(ctx, b, zero)?;
    let empty = value::empty_set(ctx)?;
    let mut cases = Vec::new();
    let mut push = |parts: &[Expr], set| -> Result<(), Error> {
        if let Some(condition) = build::conjunction(ctx, parts)? {
            cases.push(Case { condition, set });
        }
        Ok(())
    };
    if let Some(defined) = build::conjunction(ctx, &on_root)? {
        if build::decide(ctx, invertible)? != Truth::False {
            let nonzero = Facts {
                bits: FactBits(FactBits::NONZERO),
                ..Default::default()
            };
            let root = ctx.with_assumed_facts(&[(a, nonzero)], |ctx| {
                build::divide(ctx, build::negate(ctx, b)?, a)
            })?;
            push(&[invertible, defined], value::finite_set(ctx, &[root])?)?;
        }
        push(
            &[invertible, ctx.construct_builtin(F::Not, &[defined])?],
            empty,
        )?;
    } else {
        push(&[invertible], empty)?;
    }
    let family = match build::conjunction(ctx, &on_domain)? {
        None => empty,
        Some(test) if build::is_builtin(ctx, test, F::True)? => value::image_set(ctx, x, &[x])?,
        Some(test) => value::image_set_where(ctx, x, &[x], Some(test))?,
    };
    push(&[degenerate, constant_zero], family)?;
    push(&[degenerate, constant_nonzero], empty)?;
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
        // A root of a polynomial is an atom that `expand` may refuse; its
        // vanishing is decided on the value as it stands.
        let at = match build::expand(ctx, at) {
            Ok(expanded) => expanded,
            Err(error) if matches!(error.kind, ErrorKind::NotPolynomial) => at,
            Err(error) => return Err(error),
        };
        match build::algebraic_zero(ctx, at)? {
            Truth::False => {}
            Truth::True => return Ok(Truth::False),
            Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
        }
    }
    Ok(result)
}
