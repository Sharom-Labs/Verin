//! Proposed `method="polynomial"`: one polynomial equation in one unknown.
//!
//! - Rational coefficients: every root, exact, from the algebraic-number
//!   area (`all_roots`; `real_roots` for a real unknown): rationals,
//!   canonical radicals (degree 2 and binomials), and `root(...)` values.
//!   The roots are complete by the degree count (root isolation).
//! - Coefficients with parameters: cases on the leading coefficients
//!   (`c_d ≠ 0`, then `c_d = 0 ∧ c_{d-1} ≠ 0`, …), the formulas up to
//!   degree 2 (cases on the discriminant: one root where it vanishes, two
//!   otherwise; for a real unknown with real coefficients its sign), and
//!   complex binomials with nonzero rational leading coefficient; otherwise
//!   the unsolved case above degree 2.
//!
//! Several equations in the unknown: the first is solved and its
//! solutions kept where the others are decided to vanish.

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FactBits, StandardDomain, Truth, Value};

use crate::build;
use crate::domain::{self, Domain};
use crate::operation::Solver;
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    polynomials: &[Polynomial],
    unknown: Expr,
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let unknowns = [unknown];
    let first = (0..polynomials.len())
        .min_by_key(|&i| polynomials[i].total_degree())
        .unwrap_or(0);
    let mut cases = one(solver, forms, &polynomials[first], unknown, depth)?;
    if polynomials.len() > 1 {
        let others: Vec<Expr> = (0..forms.len())
            .filter(|&i| i != first)
            .map(|i| forms[i])
            .collect();
        cases = filter(solver, cases, forms, &others, &unknowns)?;
    }
    Ok(cases)
}

fn one(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    p: &Polynomial,
    unknown: Expr,
    _depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let unknowns = [unknown];
    if p.is_rational(ctx)? {
        return rational(solver, forms, p, unknown);
    }
    if let Some(cases) = complex_binomial(ctx, p, unknown)? {
        return Ok(cases);
    }
    // Only the coefficients that occur: the degree can be far larger than
    // the number of terms. An absent one is zero and makes no case.
    let mut coefficients: Vec<(u32, Expr)> =
        p.terms.iter().map(|(powers, c)| (powers[0], *c)).collect();
    coefficients.sort_by_key(|&(power, _)| power);
    if coefficients.first().is_none_or(|&(power, _)| power != 0) {
        coefficients.insert(0, (0, build::integer(ctx, 0)?));
    }
    if let [form] = forms
        && let Some(cases) = quadratic_square(ctx, *form, unknown)?
    {
        return Ok(cases);
    }
    let zeros = coefficients
        .iter()
        .map(|&(_, coefficient)| zero_conditions(ctx, coefficient))
        .collect::<Result<Vec<_>, Error>>()?;
    let mut cases = Vec::new();
    for k in (1..coefficients.len()).rev() {
        let mut parts: Vec<_> = zeros[k + 1..].iter().map(|&(is_zero, _)| is_zero).collect();
        parts.push(zeros[k].1);
        let Some(condition) = build::conjunction(ctx, &parts)? else {
            continue;
        };
        let inner = match coefficients[k].0 {
            1 => {
                let constant = coefficients[0].1;
                let root = build::divide(ctx, build::negate(ctx, constant)?, coefficients[k].1)?;
                let root = build::discharge_algebraic_guards(ctx, root)?;
                let set = value::finite_set(ctx, &[root])?;
                domain::restrict(solver, value::always(ctx, set)?, forms, &unknowns)?
            }
            2 => {
                let c = [
                    p.coefficient(ctx, &[0])?,
                    p.coefficient(ctx, &[1])?,
                    p.coefficient(ctx, &[2])?,
                ];
                quadratic(solver, forms, &c, unknown)?
            }
            _ => solver.unsolved(forms, &unknowns)?,
        };
        for case in inner {
            if let Some(condition) = build::conjunction(ctx, &[condition, case.condition])? {
                cases.push(Case {
                    condition,
                    set: case.set,
                });
            }
        }
    }
    // Every coefficient but the constant vanishes.
    let parts: Vec<_> = zeros[1..].iter().map(|&(is_zero, _)| is_zero).collect();
    if let Some(condition) = build::conjunction(ctx, &parts)? {
        let (vanishes, constant) = zeros[0];
        if let Some(all) = build::conjunction(ctx, &[condition, vanishes])? {
            cases.push(Case {
                condition: all,
                set: solver.everything(&unknowns)?,
            });
        }
        if let Some(none) = build::conjunction(ctx, &[condition, constant])? {
            cases.push(Case {
                condition: none,
                set: value::empty_set(ctx)?,
            });
        }
    }
    Ok(cases)
}

/// For `a*x^n+b=0` over the complexes, with constant nonzero rational
/// `a`, multiply any one n-th root of `-b/a` by every n-th root of unity.
/// The same set expression works when `b=0`: all its members become zero.
fn complex_binomial(
    ctx: &Ctx<'_>,
    p: &Polynomial,
    unknown: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    let degree = i64::from(p.total_degree());
    if p.terms.len() != 2
        || !(3..=16).contains(&degree)
        || domain::of(ctx, unknown)? != Domain::Complexes
    {
        return Ok(None);
    }
    let constant = p.coefficient(ctx, &[0])?;
    let leading = p.coefficient(ctx, &[degree as u32])?;
    if build::is_zero(ctx, constant)?
        || !build::rational_value(ctx, leading)?.is_some_and(|q| !q.is_zero())
        || !ctx.facts(constant)?.is_finite_scalar()
        || !verin_core_functions::generator_guards(ctx, &[constant], &[])?.is_empty()
    {
        return Ok(None);
    }
    let divisor = build::integer(ctx, degree)?;
    let target = build::divide(ctx, build::negate(ctx, constant)?, leading)?;
    let principal = ctx.power(
        target,
        build::divide(ctx, build::integer(ctx, 1)?, divisor)?,
    )?;
    let minus_one = build::integer(ctx, -1)?;
    let mut roots = Vec::new();
    for index in 0..degree {
        ctx.check()?;
        let unit = ctx.power(
            minus_one,
            build::divide(ctx, build::integer(ctx, 2 * index)?, divisor)?,
        )?;
        roots.push(build::multiply(ctx, &[principal, unit])?);
    }
    value::always(ctx, value::finite_set(ctx, &roots)?).map(Some)
}

/// Keep symbolic conditions when their truth cannot be decided exactly.
fn zero_conditions(ctx: &Ctx<'_>, e: Expr) -> Result<(Expr, Expr), Error> {
    let zero = build::integer(ctx, 0)?;
    Ok(match build::algebraic_zero(ctx, e)? {
        Truth::True => (build::truth(ctx, true)?, build::truth(ctx, false)?),
        Truth::False => (build::truth(ctx, false)?, build::truth(ctx, true)?),
        Truth::Unknown | Truth::UnknownWith(_) => {
            (build::equal(ctx, e, zero)?, build::not_equal(ctx, e, zero)?)
        }
    })
}

/// Every root of a polynomial with rational coefficients, each once.
fn rational(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    p: &Polynomial,
    unknown: Expr,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let unknowns = [unknown];
    if p.terms.is_empty() {
        return value::always(ctx, solver.everything(&unknowns)?);
    }
    if p.total_degree() == 0 {
        return value::always(ctx, value::empty_set(ctx)?);
    }
    let expression = polynomial::expression(ctx, p, &unknowns)?;
    let domain = domain::of(ctx, unknown)?;
    let operation = if domain == Domain::Reals {
        "real_roots"
    } else {
        "all_roots"
    };
    let roots = build::operation_list(
        ctx,
        operation,
        &[Value::Expr(expression), Value::Expr(unknown)],
    )?;
    let mut distinct: Vec<Expr> = Vec::with_capacity(roots.len());
    for root in roots {
        if distinct.contains(&root) {
            continue;
        }
        if let Domain::Other(_) = domain {
            match domain::admits(ctx, root, unknown)? {
                Truth::True => {}
                Truth::False => continue,
                Truth::Unknown | Truth::UnknownWith(_) => return solver.unsolved(forms, &unknowns),
            }
        }
        distinct.push(root);
    }
    value::always(ctx, value::finite_set(ctx, &distinct)?)
}

/// `c₂x² + c₁x + c₀` with `c₂ ≠ 0`.
fn quadratic(
    solver: &Solver<'_, '_>,
    forms: &[Expr],
    c: &[Expr],
    unknown: Expr,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let unknowns = [unknown];
    let four = build::integer(ctx, 4)?;
    let two = build::integer(ctx, 2)?;
    let zero = build::integer(ctx, 0)?;
    let square = ctx.power(c[1], two)?;
    let product = build::multiply(ctx, &[four, c[2], c[0]])?;
    let discriminant = build::expand(ctx, build::subtract(ctx, square, product)?)?;
    let denominator = build::multiply(ctx, &[two, c[2]])?;
    let minus_b = build::negate(ctx, c[1])?;
    let double = value::finite_set(ctx, &[build::divide(ctx, minus_b, denominator)?])?;
    let root = ctx.power(
        discriminant,
        build::divide(ctx, build::integer(ctx, 1)?, two)?,
    )?;
    let lower = build::divide(ctx, build::subtract(ctx, minus_b, root)?, denominator)?;
    let upper = build::divide(ctx, build::add(ctx, &[minus_b, root])?, denominator)?;
    let pair = value::finite_set(ctx, &[lower, upper])?;
    let domain = domain::of(ctx, unknown)?;
    let mut cases = Vec::new();
    let mut push = |condition: Expr, set: Expr| -> Result<(), Error> {
        if let Some(condition) = build::conjunction(ctx, &[condition])? {
            cases.push(Case { condition, set });
        }
        Ok(())
    };
    match domain {
        Domain::Reals => {
            let mut real = true;
            for &coefficient in c {
                if ctx
                    .facts(coefficient)?
                    .domain
                    .standard
                    .contains(StandardDomain::REALS)
                {
                    continue;
                }
                let reals = build::call(ctx, "Reals", &[])?;
                let member =
                    ctx.construct_builtin(BuiltinFunction::Element, &[coefficient, reals])?;
                real &= build::decide(ctx, member)? == Truth::True;
            }
            if !real {
                return solver.unsolved(forms, &unknowns);
            }
            let sign = ctx.facts(discriminant)?.bits;
            if sign.contains(FactBits::POSITIVE) {
                return value::always(ctx, pair);
            }
            if sign.contains(FactBits::NEGATIVE) {
                return value::always(ctx, value::empty_set(ctx)?);
            }
            let greater = ctx.construct_builtin(BuiltinFunction::Greater, &[discriminant, zero])?;
            let less = ctx.construct_builtin(BuiltinFunction::Less, &[discriminant, zero])?;
            // A closed transcendental coefficient may have no algebraic
            // sign, but certified enclosures can still separate it from zero.
            // An overlapping enclosure does not prove a double root.
            let prove = |order| match build::decide(ctx, order)? {
                Truth::Unknown | Truth::UnknownWith(_) => build::decide_real_order(ctx, order),
                decided => Ok(decided),
            };
            if prove(greater)? == Truth::True {
                return value::always(ctx, pair);
            }
            if prove(less)? == Truth::True {
                return value::always(ctx, value::empty_set(ctx)?);
            }
            push(greater, pair)?;
            push(build::equal(ctx, discriminant, zero)?, double)?;
            push(less, value::empty_set(ctx)?)?;
        }
        _ => match build::algebraic_zero(ctx, discriminant)? {
            Truth::True => push(build::truth(ctx, true)?, double)?,
            Truth::False => push(build::truth(ctx, true)?, pair)?,
            Truth::Unknown | Truth::UnknownWith(_) => {
                push(build::equal(ctx, discriminant, zero)?, double)?;
                push(build::not_equal(ctx, discriminant, zero)?, pair)?;
            }
        },
    }
    if let Domain::Other(_) = domain {
        return domain::restrict(solver, cases, forms, &unknowns);
    }
    Ok(cases)
}

/// `cases` with only the solutions at which every one of `others` is
/// decided to vanish; anything undecided becomes unsolved.
pub(crate) fn filter(
    solver: &Solver<'_, '_>,
    cases: Vec<Case>,
    forms: &[Expr],
    others: &[Expr],
    unknowns: &[Expr],
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let mut result = Vec::with_capacity(cases.len());
    for case in cases {
        let set = match value::finite_members(ctx, case.set)? {
            Some(members) => {
                let mut kept = Vec::new();
                let mut undecided = false;
                for member in members {
                    match vanishes_at(ctx, others, unknowns, member)? {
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
            None => solver.unsolved_set(forms, unknowns)?,
        };
        result.push(Case {
            condition: case.condition,
            set,
        });
    }
    Ok(result)
}

/// Whether every one of `forms` is zero at the solution `element`.
pub(crate) fn vanishes_at(
    ctx: &Ctx<'_>,
    forms: &[Expr],
    unknowns: &[Expr],
    element: Expr,
) -> Result<Truth, Error> {
    let values = value::element_values(ctx, element, unknowns.len())?;
    let replacements: Vec<(Expr, Expr)> = unknowns.iter().copied().zip(values).collect();
    let mut result = Truth::True;
    for &form in forms {
        let Some(at) = build::substitute(ctx, form, &replacements)? else {
            return Ok(Truth::False);
        };
        let at = build::expand(ctx, at)?;
        match build::algebraic_zero(ctx, at)? {
            Truth::True => {}
            Truth::False => return Ok(Truth::False),
            Truth::Unknown | Truth::UnknownWith(_) => result = Truth::Unknown,
        }
    }
    Ok(result)
}

/// A rational quadratic in an unexpanded square can be inverted without
/// a general symbolic quartic formula. The outer square supplies two
/// complex levels, and the quadratic supplies both preimages of each.
fn quadratic_square(ctx: &Ctx<'_>, form: Expr, x: Expr) -> Result<Option<Vec<Case>>, Error> {
    use BuiltinFunction as F;
    if domain::of(ctx, x)? != Domain::Complexes {
        return Ok(None);
    }
    let Some(&[left, right]) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let two = build::integer(ctx, 2)?;
    let (inner, offset) = match build::builtin_arguments(ctx, left, F::Power)? {
        Some(&[base, exponent]) if exponent == two => (base, right),
        _ => match build::builtin_arguments(ctx, right, F::Power)? {
            Some(&[base, exponent]) if exponent == two => (base, left),
            _ => return Ok(None),
        },
    };
    if build::mentions(ctx, offset, &[x])?
        || !ctx.facts(offset)?.is_finite_scalar()
        || !verin_core_functions::generator_guards(ctx, &[inner, offset], &[])?.is_empty()
    {
        return Ok(None);
    }
    let Some(p) = polynomial::read(ctx, inner, &[x])? else {
        return Ok(None);
    };
    if p.total_degree() != 2 || !p.is_rational(ctx)? {
        return Ok(None);
    }
    let a = p.coefficient(ctx, &[2])?;
    let b = p.coefficient(ctx, &[1])?;
    let c = p.coefficient(ctx, &[0])?;
    let half = build::divide(ctx, build::integer(ctx, 1)?, two)?;
    let level = ctx.power(build::negate(ctx, offset)?, half)?;
    let twice_a = build::multiply(ctx, &[two, a])?;
    let four_a = build::multiply(ctx, &[two, twice_a])?;
    let minus_b = build::negate(ctx, b)?;
    let b_squared = ctx.power(b, two)?;
    let mut roots = Vec::with_capacity(4);
    for target in [level, build::negate(ctx, level)?] {
        let discriminant = build::subtract(
            ctx,
            b_squared,
            build::multiply(ctx, &[four_a, build::subtract(ctx, c, target)?])?,
        )?;
        let discriminant_root = ctx.power(discriminant, half)?;
        for radical in [discriminant_root, build::negate(ctx, discriminant_root)?] {
            roots.push(build::divide(
                ctx,
                build::add(ctx, &[minus_b, radical])?,
                twice_a,
            )?);
        }
    }
    value::always(ctx, value::finite_set(ctx, &roots)?).map(Some)
}
