//! Positive real bases only. For two terms, division by a positive
//! exponential reduces the equation to a single monotone exponential (or
//! a constant). Commensurate powers reduce to a polynomial on t > 0.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, Expr, FactBits, Facts, Rational, SymbolOptions, Truth, Value,
};

use crate::build;
use crate::domain::{self, Domain};
use crate::operation::Solver;
use crate::value::{self, Case};

/// Far from the indices the introduced parameters count up from: an index
/// names one symbol with one domain.
const STAND_IN: u32 = u32::MAX - 66;

#[derive(Clone, Copy)]
struct Term {
    coefficient: Expr,
    base: Expr,
    slope: i64,
}

fn terms(ctx: &Ctx<'_>, form: Expr, x: Expr) -> Result<Option<Vec<Term>>, Error> {
    let one = build::integer(ctx, 1)?;
    let mut out = Vec::new();
    for &term in build::builtin_arguments(ctx, form, F::Add)?.unwrap_or(std::slice::from_ref(&form))
    {
        let mut factors = Vec::new();
        let mut power = None;
        for &factor in
            build::builtin_arguments(ctx, term, F::Multiply)?.unwrap_or(std::slice::from_ref(&term))
        {
            if !build::mentions(ctx, factor, &[x])? {
                factors.push(factor);
                continue;
            }
            let Some(&[base, exponent]) = build::builtin_arguments(ctx, factor, F::Power)? else {
                return Ok(None);
            };
            if power.is_some() || build::mentions(ctx, base, &[x])? {
                return Ok(None);
            }
            let Some(p) = crate::polynomial::read(ctx, exponent, &[x])? else {
                return Ok(None);
            };
            if p.total_degree() != 1 {
                return Ok(None);
            }
            let Some(slope) = build::rational_value(ctx, p.coefficient(ctx, &[1])?)?
                .filter(|q| *q.denominator() == verin_kernel::Integer::ONE)
                .and_then(|q| q.numerator().to_i64())
                .filter(|m| (-64..=64).contains(m))
            else {
                return Ok(None);
            };
            if slope == 0 {
                return Ok(None);
            }
            let offset = p.coefficient(ctx, &[0])?;
            // An exact integer offset avoids a new reality/domain condition.
            if !build::rational_value(ctx, offset)?
                .is_some_and(|q| *q.denominator() == verin_kernel::Integer::ONE)
            {
                return Ok(None);
            }
            if !build::is_zero(ctx, offset)? {
                factors.push(ctx.power(base, offset)?);
            }
            power = Some((base, slope));
        }
        let (base, slope) = power.unwrap_or((one, 0));
        out.push(Term {
            coefficient: build::multiply(ctx, &factors)?,
            base,
            slope,
        });
    }
    Ok(Some(out))
}

fn positive(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Element, &[e, build::call(ctx, "PositiveReals", &[])?])
}

fn log(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.construct_builtin(F::Log, &[e])
}

/// The branch containing this quotient proves the base positive and not one.
/// Therefore no extra `log(base) != 0` restriction belongs on its root.
fn inverse_value(ctx: &Ctx<'_>, ratio: Expr, base: Expr) -> Result<Expr, Error> {
    let numerator = log(ctx, ratio)?;
    let denominator = log(ctx, base)?;
    let facts = Facts {
        bits: FactBits(FactBits::NONZERO),
        ..Facts::default()
    };
    ctx.with_assumed_facts(&[(denominator, facts)], |ctx| {
        build::divide(ctx, numerator, denominator)
    })
}

fn push(ctx: &Ctx<'_>, cases: &mut Vec<Case>, parts: &[Expr], set: Expr) -> Result<(), Error> {
    if let Some(condition) = build::conjunction(ctx, parts)? {
        cases.push(Case { condition, set });
    }
    Ok(())
}

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let Some(mut terms) = terms(ctx, form, x)? else {
        return nonlinear_exponent(solver, form, x, depth);
    };
    if terms.len() == 1 {
        terms.push(Term {
            coefficient: build::integer(ctx, 0)?,
            base: build::integer(ctx, 1)?,
            slope: 0,
        });
    }
    let bases = terms
        .iter()
        .map(|t| positive(ctx, t.base))
        .collect::<Result<Vec<_>, _>>()?;
    let Some(allowed) = build::conjunction(ctx, &bases)? else {
        return Ok(None);
    };
    let mut cases = if let Some(cases) = polynomial(solver, &terms, x)? {
        cases
    } else if let [a, b] = terms.as_slice()
        && let Some(cases) = two_terms(solver, *a, *b, x)?
    {
        cases
    } else {
        return Ok(None);
    };
    if build::decide(ctx, allowed)? != Truth::True {
        let mut conditioned = Vec::new();
        for case in cases {
            push(ctx, &mut conditioned, &[allowed, case.condition], case.set)?;
        }
        conditioned.push(Case {
            condition: ctx.construct_builtin(F::Not, &[allowed])?,
            set: solver.unsolved_set(&[form], &[x])?,
        });
        cases = conditioned;
    }
    Ok(Some(cases))
}

/// For positive rational `b ≠ 1`, `b^u = c` has no real preimage when
/// `c ≤ 0`. When `b` and `c` are exact rational powers of a common base,
/// invert to the rational level of `u`, then solve the inner polynomial.
fn nonlinear_exponent(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut dependent = None;
    let mut constant = Vec::new();
    for &term in build::builtin_arguments(ctx, form, F::Add)?.unwrap_or(std::slice::from_ref(&form))
    {
        if build::mentions(ctx, term, &[x])? {
            if dependent.replace(term).is_some() {
                return Ok(None);
            }
        } else {
            constant.push(term);
        }
    }
    let Some(term) = dependent else {
        return Ok(None);
    };
    let mut power = None;
    let mut coefficient = Vec::new();
    for &factor in
        build::builtin_arguments(ctx, term, F::Multiply)?.unwrap_or(std::slice::from_ref(&term))
    {
        if build::mentions(ctx, factor, &[x])? {
            let Some(&[base, exponent]) = build::builtin_arguments(ctx, factor, F::Power)? else {
                return Ok(None);
            };
            let Some(base) = build::rational_value(ctx, base)? else {
                return Ok(None);
            };
            if base.signum() <= 0
                || base == Rational::ONE
                || power.replace((base, exponent)).is_some()
            {
                return Ok(None);
            }
        } else if build::rational_value(ctx, factor)?.is_some_and(|q| !q.is_zero()) {
            coefficient.push(factor);
        } else {
            return Ok(None);
        }
    }
    let Some((base, exponent)) = power else {
        return Ok(None);
    };
    let Some(p) = crate::polynomial::read(ctx, exponent, &[x])? else {
        return Ok(None);
    };
    if p.total_degree() < 2 || !p.is_rational(ctx)? {
        return Ok(None);
    }
    let right = build::negate(ctx, build::add(ctx, &constant)?)?;
    let right = build::divide(ctx, right, build::multiply(ctx, &coefficient)?)?;
    let Some(right) = build::rational_value(ctx, right)? else {
        return Ok(None);
    };
    if right.signum() <= 0 {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    let level = if right == Rational::ONE {
        build::integer(ctx, 0)?
    } else {
        let bases = [base, right];
        let Some(g) = generator(ctx, &bases)? else {
            return Ok(None);
        };
        let mut powers = [None, None];
        for i in -16..=16 {
            let q = g.power(i, ctx.run())?;
            for (target, found) in bases.iter().zip(&mut powers) {
                if *target == q {
                    *found = Some(i);
                }
            }
        }
        let [Some(base_power), Some(right_power)] = powers else {
            return Ok(None);
        };
        build::divide(
            ctx,
            build::integer(ctx, right_power)?,
            build::integer(ctx, base_power)?,
        )?
    };
    let residual = build::subtract(ctx, exponent, level)?;
    solver.solve(&[residual], &[x], depth + 1).map(Some)
}

fn two_terms(
    solver: &Solver<'_, '_>,
    a: Term,
    b: Term,
    x: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let zero = build::integer(ctx, 0)?;
    let all = solver.everything(&[x])?;
    let empty = value::empty_set(ctx)?;
    let base_a = ctx.power(a.base, build::integer(ctx, a.slope)?)?;
    let base_b = ctx.power(b.base, build::integer(ctx, b.slope)?)?;
    let sum = build::add(ctx, &[a.coefficient, b.coefficient])?;
    let equal_base = build::equal(ctx, base_a, base_b)?;
    let different = build::not_equal(ctx, base_a, base_b)?;
    let a_zero = build::equal(ctx, a.coefficient, zero)?;
    let b_zero = build::equal(ctx, b.coefficient, zero)?;
    let a_nonzero = build::not_equal(ctx, a.coefficient, zero)?;
    let b_nonzero = build::not_equal(ctx, b.coefficient, zero)?;
    let mut cases = Vec::new();
    push(
        ctx,
        &mut cases,
        &[equal_base, build::equal(ctx, sum, zero)?],
        all,
    )?;
    push(
        ctx,
        &mut cases,
        &[equal_base, build::not_equal(ctx, sum, zero)?],
        empty,
    )?;
    push(ctx, &mut cases, &[different, a_zero, b_zero], all)?;
    push(ctx, &mut cases, &[different, a_zero, b_nonzero], empty)?;
    if build::conjunction(ctx, &[a_nonzero, different])?.is_some() {
        // Instead of testing a quotient with a possibly zero denominator,
        // test its numerator after multiplying by the conjugate. Division
        // by |a|² preserves positive real membership wherever a != 0.
        let rhs = build::negate(ctx, b.coefficient)?;
        let a_conjugate = if ctx
            .facts(a.coefficient)?
            .domain
            .standard
            .contains(verin_kernel::StandardDomain::REALS)
        {
            a.coefficient
        } else if let Some(conjugate) = ctx.registry().function("conjugate") {
            ctx.construct(conjugate, &[a.coefficient])?
        } else {
            return Ok(None);
        };
        let same_sign = positive(ctx, build::multiply(ctx, &[rhs, a_conjugate])?)?;
        push(
            ctx,
            &mut cases,
            &[
                a_nonzero,
                different,
                ctx.construct_builtin(F::Not, &[same_sign])?,
            ],
            empty,
        )?;
        if let Some(condition) = build::conjunction(ctx, &[different, same_sign])? {
            let ratio = build::divide(ctx, rhs, a.coefficient)?;
            let root = inverse_value(ctx, ratio, build::divide(ctx, base_a, base_b)?)?;
            cases.push(Case {
                condition,
                set: value::finite_set(ctx, &[root])?,
            });
        }
    }
    Ok(Some(cases))
}

/// Euclid's algorithm on logarithms, using only exact rational divisions.
/// Stop after a bounded number of steps; a failed match proves nothing.
fn generator(ctx: &Ctx<'_>, bases: &[Rational]) -> Result<Option<Rational>, Error> {
    let mut g = Rational::ONE;
    let mut budget = 64;
    for base in bases {
        let mut h = if base < &Rational::ONE {
            Rational::ONE.divide(base, ctx.run())?
        } else {
            base.clone()
        };
        while h != Rational::ONE {
            if budget == 0
                || [&g, &h]
                    .iter()
                    .any(|q| q.numerator().bit_length().max(q.denominator().bit_length()) > 256)
            {
                return Ok(None);
            }
            budget -= 1;
            if g < h {
                std::mem::swap(&mut g, &mut h);
            }
            g = g.divide(&h, ctx.run())?;
        }
    }
    Ok((g != Rational::ONE).then_some(g))
}

fn polynomial(
    solver: &Solver<'_, '_>,
    terms: &[Term],
    x: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(first) = terms.iter().find(|t| t.slope != 0) else {
        return Ok(None);
    };
    let (base, degrees) = if terms.iter().all(|t| t.slope == 0 || t.base == first.base) {
        (
            first.base,
            terms.iter().map(|t| t.slope).collect::<Vec<_>>(),
        )
    } else {
        let mut bases = Vec::with_capacity(terms.len());
        for term in terms {
            let Some(q) = build::rational_value(ctx, term.base)?.filter(|q| q.signum() > 0) else {
                return Ok(None);
            };
            bases.push(q);
        }
        let Some(g) = generator(ctx, &bases)? else {
            return Ok(None);
        };
        let powers = (-16..=16)
            .map(|i| g.power(i, ctx.run()))
            .collect::<Result<Vec<_>, _>>()?;
        let mut degrees = Vec::with_capacity(terms.len());
        for (term, base) in terms.iter().zip(bases) {
            let Some(i) = powers.iter().position(|q| *q == base) else {
                return Ok(None);
            };
            degrees.push((i as i64 - 16) * term.slope);
        }
        (ctx.rational(g)?, degrees)
    };
    let min = *degrees.iter().min().unwrap_or(&0);
    let max = *degrees.iter().max().unwrap_or(&0);
    if max - min > 32 {
        return Ok(None);
    }
    for t in terms {
        if build::rational_value(ctx, t.coefficient)?.is_none() {
            return Ok(None);
        }
    }
    let one = build::integer(ctx, 1)?;
    let zero = build::integer(ctx, 0)?;
    let stand_in = ctx.fresh_symbol(
        STAND_IN,
        SymbolOptions {
            domain: Some(build::call(ctx, "Reals", &[])?),
            ..Default::default()
        },
    )?;
    let monomials = terms
        .iter()
        .zip(degrees)
        .map(|(term, d)| {
            if d == min {
                return Ok(term.coefficient);
            }
            build::multiply(
                ctx,
                &[
                    term.coefficient,
                    ctx.power(stand_in, build::integer(ctx, d - min)?)?,
                ],
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let p = build::add(ctx, &monomials)?;
    if build::is_zero(ctx, p)? {
        return value::always(ctx, solver.everything(&[x])?).map(Some);
    }
    let mut cases = Vec::new();
    let equal_one = build::equal(ctx, base, one)?;
    let other = build::not_equal(ctx, base, one)?;
    if build::conjunction(ctx, &[equal_one])?.is_some() {
        let coefficients = terms.iter().map(|t| t.coefficient).collect::<Vec<_>>();
        let set = if build::is_zero(ctx, build::add(ctx, &coefficients)?)? {
            solver.everything(&[x])?
        } else {
            value::empty_set(ctx)?
        };
        push(ctx, &mut cases, &[equal_one], set)?;
    }
    if let Some(condition) = build::conjunction(ctx, &[other])? {
        let roots = if build::mentions(ctx, p, &[stand_in])? {
            build::operation_list(ctx, "real_roots", &[Value::Expr(p), Value::Expr(stand_in)])?
        } else {
            Vec::new()
        };
        let mut solutions = Vec::new();
        for root in roots {
            let gt = ctx.construct_builtin(F::Greater, &[root, zero])?;
            let le = ctx.construct_builtin(F::LessOrEqual, &[root, zero])?;
            if build::qualification(ctx, &[le])?.is_none() || build::decide(ctx, gt)? == Truth::True
            {
                let root = inverse_value(ctx, root, base)?;
                if !solutions.contains(&root) {
                    solutions.push(root);
                }
            } else if build::qualification(ctx, &[gt])?.is_some() {
                return Ok(None);
            }
        }
        cases.push(Case {
            condition,
            set: value::finite_set(ctx, &solutions)?,
        });
    }
    Ok(Some(cases))
}
