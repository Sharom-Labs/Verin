//! On the reals, `w*exp(w)` decreases from 0 (not attained) to -1/e on
//! (-infinity,-1] and increases from -1/e to infinity on [-1,infinity).

use std::cmp::Ordering;

use verin_checking::checkers::roots::minimal::area;
use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Truth};

use crate::build;
use crate::domain::{self, Domain};
use crate::operation::Solver;
use crate::value::{self, Case};

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let mut other = Vec::new();
    let mut product = None;
    let one = build::integer(ctx, 1)?;
    let terms = build::builtin_arguments(ctx, form, F::Add)?.unwrap_or(std::slice::from_ref(&form));
    for &term in terms {
        if !build::mentions(ctx, term, &[x])? {
            other.push(term);
            continue;
        }
        if product.is_some() {
            return Ok(None);
        }
        product = composed_product(ctx, term, x)?;
        if product.is_none() {
            return Ok(None);
        }
    }
    let Some((kernel, scale, coefficient)) = product else {
        return Ok(None);
    };
    let target = build::negate(ctx, build::add(ctx, &other)?)?;
    let z = build::divide(ctx, build::multiply(ctx, &[scale, target])?, coefficient)?;
    if kernel != x || scale != one {
        return positive_preimages(solver, kernel, scale, z, x, depth);
    }
    let real = ctx.construct_builtin(F::Element, &[z, build::call(ctx, "Reals", &[])?])?;
    let reality = build::decide(ctx, real)?;
    if reality == Truth::False {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    let zero = build::integer(ctx, 0)?;
    let minus_one = build::integer(ctx, -1)?;
    let e = build::call(ctx, "E", &[])?;
    let minimum = build::divide(ctx, minus_one, e)?;
    let against_zero = order(ctx, z, zero)?;
    let against_min = if matches!(against_zero, Some(Ordering::Equal | Ordering::Greater)) {
        Some(Ordering::Greater)
    } else {
        order(ctx, z, minimum)?
    };
    let cmp = |op, rhs, known| match known {
        Some(o) => build::truth(
            ctx,
            match op {
                F::Less => o == Ordering::Less,
                F::Equal => o == Ordering::Equal,
                F::Greater => o == Ordering::Greater,
                F::GreaterOrEqual => o != Ordering::Less,
                _ => unreachable!(),
            },
        ),
        None => ctx.construct_builtin(op, &[z, rhs]),
    };
    let below = cmp(F::Less, minimum, against_min)?;
    let at_min = cmp(F::Equal, minimum, against_min)?;
    let above_min = cmp(F::Greater, minimum, against_min)?;
    let negative = cmp(F::Less, zero, against_zero)?;
    let nonnegative = cmp(F::GreaterOrEqual, zero, against_zero)?;
    let mut cases = Vec::new();
    let branches = |indices: &[Expr]| {
        let roots = indices
            .iter()
            .map(|&k| build::call(ctx, "lambert_w", &[z, k]))
            .collect::<Result<Vec<_>, _>>()?;
        value::finite_set(ctx, &roots)
    };
    for (tests, indices, at_branch_point) in [
        ([real, below, build::truth(ctx, true)?], &[][..], false),
        ([real, at_min, build::truth(ctx, true)?], &[][..], true),
        ([real, above_min, negative], &[zero, minus_one][..], false),
        (
            [real, nonnegative, build::truth(ctx, true)?],
            &[zero][..],
            false,
        ),
    ] {
        if let Some(condition) = build::conjunction(ctx, &tests)? {
            let set = if at_branch_point {
                value::finite_set(ctx, &[minus_one])?
            } else {
                branches(indices)?
            };
            cases.push(Case { condition, set });
        }
    }
    if reality != Truth::True {
        cases.push(Case {
            condition: ctx.construct_builtin(F::Not, &[real])?,
            set: value::empty_set(ctx)?,
        });
    }
    Ok(Some(cases))
}

/// Match `c*h*exp(k*h)` with nonzero rational scales and a rational
/// polynomial `h`. Matching the kernel exactly avoids cancellations that
/// could erase a restriction on `x`.
fn composed_product(
    ctx: &Ctx<'_>,
    term: Expr,
    x: Expr,
) -> Result<Option<(Expr, Expr, Expr)>, Error> {
    let Some(factors) = build::builtin_arguments(ctx, term, F::Multiply)? else {
        return Ok(None);
    };
    let mut h = None;
    let mut u = None;
    let mut scales = Vec::new();
    for &factor in factors {
        if build::rational_value(ctx, factor)?.is_some_and(|q| q.signum() != 0) {
            scales.push(factor);
        } else if let Some(&[argument]) = build::builtin_arguments(ctx, factor, F::Exp)? {
            if u.replace(argument).is_some() {
                return Ok(None);
            }
        } else if h.replace(factor).is_some() {
            return Ok(None);
        }
    }
    let (Some(h), Some(u)) = (h, u) else {
        return Ok(None);
    };
    let Some(p) = crate::polynomial::read(ctx, h, &[x])? else {
        return Ok(None);
    };
    if !(1..=2).contains(&p.total_degree()) || !p.is_rational(ctx)? {
        return Ok(None);
    }
    let k = if u == h {
        build::integer(ctx, 1)?
    } else if let Some(&[a, b]) = build::builtin_arguments(ctx, u, F::Multiply)? {
        if a == h {
            b
        } else if b == h {
            a
        } else {
            return Ok(None);
        }
    } else {
        return Ok(None);
    };
    if !build::rational_value(ctx, k)?.is_some_and(|q| q.signum() != 0) {
        return Ok(None);
    }
    Ok(Some((h, k, build::multiply(ctx, &scales)?)))
}

/// For a proved positive right side there is exactly one real `w`.
/// Solve `h(x) = w/k` using the real principal branch.
fn positive_preimages(
    solver: &Solver<'_, '_>,
    kernel: Expr,
    scale: Expr,
    z: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let Some(z_value) = build::rational_value(ctx, z)? else {
        return Ok(None);
    };
    if z_value.signum() <= 0 {
        return Ok(None);
    }
    let zero = build::integer(ctx, 0)?;
    let w = build::call(ctx, "lambert_w", &[z, zero])?;
    let target = build::divide(ctx, w, scale)?;
    let equation = build::subtract(ctx, kernel, target)?;
    let cases = solver.solve(&[equation], &[x], depth + 1)?;
    let [case] = cases.as_slice() else {
        return Ok(None);
    };
    if !build::is_builtin(ctx, case.condition, F::True)?
        || value::finite_members(ctx, case.set)?.is_none()
    {
        return Ok(None);
    }
    Ok(Some(cases))
}

/// For real `x` in `a*x+b+c*exp(d*x+e)=0`, all three of `a,c,d`
/// nonzero, put `w = -d*(x+b/a)`. Then
/// `w*exp(w)=(d*c/a)*exp(e-d*b/a)`, a bijective affine pullback.
pub(crate) fn affine_sum(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let Some(terms) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let mut exponential = None;
    let mut rest = Vec::new();
    for &term in terms {
        if let Some((scale, exponent)) = scaled_exponential(ctx, term)?
            && build::mentions(ctx, exponent, &[x])?
        {
            if exponential.replace((scale, exponent)).is_some() {
                return Ok(None);
            }
        } else {
            rest.push(term);
        }
    }
    let Some((c, exponent)) = exponential else {
        return Ok(None);
    };
    let affine = |e| -> Result<Option<(Expr, Expr)>, Error> {
        let Some(p) = crate::polynomial::read(ctx, e, &[x])? else {
            return Ok(None);
        };
        if p.total_degree() != 1 || !p.is_rational(ctx)? {
            return Ok(None);
        }
        Ok(Some((p.coefficient(ctx, &[1])?, p.coefficient(ctx, &[0])?)))
    };
    let (Some((a, b)), Some((d, e))) = (affine(build::add(ctx, &rest)?)?, affine(exponent)?) else {
        return Ok(None);
    };
    let offset = build::divide(ctx, b, a)?;
    let exponent = build::subtract(ctx, e, build::multiply(ctx, &[d, offset])?)?;
    let scale = build::divide(ctx, build::multiply(ctx, &[d, c])?, a)?;
    let target = build::multiply(ctx, &[scale, ctx.construct_builtin(F::Exp, &[exponent])?])?;
    let Some(cases) = real_w_preimages(solver, target, depth)? else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for case in cases {
        let Some(roots) = value::finite_members(ctx, case.set)? else {
            return Ok(None);
        };
        let roots = roots
            .iter()
            .map(|&root| {
                let ratio = build::divide(ctx, build::negate(ctx, root)?, d)?;
                build::subtract(ctx, ratio, offset)
            })
            .collect::<Result<Vec<_>, _>>()?;
        out.push(Case {
            condition: case.condition,
            set: value::finite_set(ctx, &roots)?,
        });
    }
    Ok(Some(out))
}

/// On `x ≠ 0`, `a/x+c*exp(k*x)=0` becomes `w*exp(w)=-k*a/c`
/// with `w=k*x`. The forbidden preimage `w=0` exists exactly at `a=0`,
/// so remove that *level* before constructing the solution cases.
pub(crate) fn reciprocal_sum(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let Some(&[left, right]) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let (c, exponent, reciprocal) = if let Some((c, e)) = scaled_exponential(ctx, left)? {
        (c, e, right)
    } else if let Some((c, e)) = scaled_exponential(ctx, right)? {
        (c, e, left)
    } else {
        return Ok(None);
    };
    let Some(p) = crate::polynomial::read(ctx, exponent, &[x])? else {
        return Ok(None);
    };
    if p.total_degree() != 1
        || !p.is_rational(ctx)?
        || !build::is_zero(ctx, p.coefficient(ctx, &[0])?)?
    {
        return Ok(None);
    }
    let k = p.coefficient(ctx, &[1])?;
    let inverse = ctx.power(x, build::integer(ctx, -1)?)?;
    let mut factors = Vec::new();
    let mut found = false;
    for &factor in build::builtin_arguments(ctx, reciprocal, F::Multiply)?
        .unwrap_or(std::slice::from_ref(&reciprocal))
    {
        if factor == inverse && !found {
            found = true;
        } else if build::mentions(ctx, factor, &[x])? {
            return Ok(None);
        } else {
            factors.push(factor);
        }
    }
    if !found {
        return Ok(None);
    }
    let a = build::multiply(ctx, &factors)?;
    if !ctx
        .facts(a)?
        .domain
        .standard
        .contains(verin_kernel::StandardDomain::REALS)
        || !verin_core_functions::generator_guards(ctx, &[a], &[])?.is_empty()
    {
        return Ok(None);
    }
    let zero = build::integer(ctx, 0)?;
    let nonzero = build::not_equal(ctx, a, zero)?;
    let otherwise = build::equal(ctx, a, zero)?;
    let target = build::divide(ctx, build::negate(ctx, build::multiply(ctx, &[a, k])?)?, c)?;
    let Some(cases) = real_w_preimages(solver, target, depth)? else {
        return Ok(None);
    };
    let mut out = Vec::new();
    for case in cases {
        let Some(condition) = build::conjunction(ctx, &[case.condition, nonzero])? else {
            continue;
        };
        let Some(roots) = value::finite_members(ctx, case.set)? else {
            return Ok(None);
        };
        let roots = roots
            .iter()
            .map(|&w| build::divide(ctx, w, k))
            .collect::<Result<Vec<_>, _>>()?;
        out.push(Case {
            condition,
            set: value::finite_set(ctx, &roots)?,
        });
    }
    if let Some(condition) = build::conjunction(ctx, &[otherwise])? {
        out.push(Case {
            condition,
            set: value::empty_set(ctx)?,
        });
    }
    Ok(Some(out))
}

/// Solve the common real Lambert relation, with all parameters confined
/// to the branch that proved the target's range.
fn real_w_preimages(
    solver: &Solver<'_, '_>,
    target: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let fork = solver.for_arm();
    let index = fork.next_integer_parameter.get();
    let Some(next) = index.checked_add(1) else {
        return Ok(None);
    };
    let w = ctx.fresh_symbol(
        index,
        verin_kernel::SymbolOptions {
            domain: Some(build::call(ctx, "Reals", &[])?),
            ..Default::default()
        },
    )?;
    fork.next_integer_parameter.set(next);
    let product = build::multiply(ctx, &[w, ctx.construct_builtin(F::Exp, &[w])?])?;
    let residual = build::subtract(ctx, product, target)?;
    let cases = fork.solve(&[residual], &[w], depth + 1)?;
    // Fresh indices stay taken even when the cases can't be used.
    solver
        .next_integer_parameter
        .set(fork.next_integer_parameter.get());
    if !fork.definedness.borrow().is_empty() {
        return Ok(None);
    }
    Ok(Some(cases))
}

fn scaled_exponential(ctx: &Ctx<'_>, term: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    if let Some(&[exponent]) = build::builtin_arguments(ctx, term, F::Exp)? {
        return Ok(Some((build::integer(ctx, 1)?, exponent)));
    }
    let Some(&[left, right]) = build::builtin_arguments(ctx, term, F::Multiply)? else {
        return Ok(None);
    };
    for (scale, exponential) in [(left, right), (right, left)] {
        if build::rational_value(ctx, scale)?.is_some_and(|q| !q.is_zero())
            && let Some(&[exponent]) = build::builtin_arguments(ctx, exponential, F::Exp)?
        {
            return Ok(Some((scale, exponent)));
        }
    }
    Ok(None)
}

/// On the reals, `x^2=b^x` with positive `b ≠ 1` gives precisely
/// two signed equations `x=±exp(x*log(b)/2)`. Neither permits `x=0`.
/// With `w=-x*log(b)/2`, their Lambert targets are `∓log(b)/2`.
pub(crate) fn squared_power(
    solver: &Solver<'_, '_>,
    form: Expr,
    x: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    if ctx.registry().function("lambert_w").is_none() || domain::of(ctx, x)? != Domain::Reals {
        return Ok(None);
    }
    let Some(&[left, right]) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let two = build::integer(ctx, 2)?;
    let square = ctx.power(x, two)?;
    let negative = build::negate(ctx, square)?;
    let exponential = if left == square {
        build::negate(ctx, right)?
    } else if right == square {
        build::negate(ctx, left)?
    } else if left == negative {
        right
    } else if right == negative {
        left
    } else {
        return Ok(None);
    };
    let Some(&[base, power]) = build::builtin_arguments(ctx, exponential, F::Power)? else {
        return Ok(None);
    };
    let Some(b) = build::rational_value(ctx, base)? else {
        return Ok(None);
    };
    if power != x || b.signum() <= 0 || b == verin_kernel::Rational::ONE {
        return Ok(None);
    }
    let slope = build::divide(ctx, ctx.construct_builtin(F::Log, &[base])?, two)?;
    let targets = [slope, build::negate(ctx, slope)?];
    let mut preimages = Vec::new();
    for target in targets {
        let Some(cases) = real_w_preimages(solver, target, depth)? else {
            return Ok(None);
        };
        let mut branch = Vec::new();
        for case in cases {
            let Some(roots) = value::finite_members(ctx, case.set)? else {
                return Ok(None);
            };
            // Positive b different from 1 proves this denominator nonzero.
            let facts = verin_kernel::Facts {
                bits: verin_kernel::FactBits(verin_kernel::FactBits::NONZERO),
                ..Default::default()
            };
            let roots = ctx.with_assumed_facts(&[(slope, facts)], |ctx| {
                roots
                    .iter()
                    .map(|&w| build::divide(ctx, build::negate(ctx, w)?, slope))
                    .collect::<Result<Vec<_>, _>>()
            })?;
            branch.push((case.condition, roots));
        }
        preimages.push(branch);
    }
    let mut cases = Vec::new();
    for (c1, roots1) in &preimages[0] {
        for (c2, roots2) in &preimages[1] {
            if let Some(condition) = build::conjunction(ctx, &[*c1, *c2])? {
                let roots = [roots1.as_slice(), roots2.as_slice()].concat();
                cases.push(Case {
                    condition,
                    set: value::finite_set(ctx, &roots)?,
                });
            }
        }
    }
    Ok(Some(cases))
}

/// Strict order from disjoint guaranteed enclosures, never equality by proximity.
fn order(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<Option<Ordering>, Error> {
    if a == b {
        return Ok(Some(Ordering::Equal));
    }
    for (f, o) in [
        (F::Less, Ordering::Less),
        (F::Greater, Ordering::Greater),
        (F::Equal, Ordering::Equal),
    ] {
        if build::decide(ctx, ctx.construct_builtin(f, &[a, b])?)? == Truth::True {
            return Ok(Some(o));
        }
    }
    for bits in [32, 64, 128, 256, 512, 1024] {
        ctx.check()?;
        let bounds = |e| match area(ctx, e, bits) {
            Err(e) if e.kind == ErrorKind::PrecisionNotReached => Ok(None),
            other => other,
        };
        let (Some(a), Some(b)) = (bounds(a)?, bounds(b)?) else {
            break;
        };
        if a.real_upper < b.real_lower {
            return Ok(Some(Ordering::Less));
        }
        if b.real_upper < a.real_lower {
            return Ok(Some(Ordering::Greater));
        }
    }
    Ok(None)
}
