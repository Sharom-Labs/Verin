//! Proposed `method="inverse"`: one equation in one unknown where the
//! unknown occurs only inside one function call `h(u)` (a kernel). The
//! equation is solved as a polynomial or Laurent polynomial in a stand-in
//! `t = h(u)`; each value
//! `t = v` is inverted with every branch (`exp(u) = v` gives
//! `u = log(v) + 2πⅈn` for a complex `u`, `u = log(v)` for a real `u` where
//! `v > 0`), and `u = w` is solved for the unknown. Families range over a
//! fresh integer symbol `n`. A kernel without a complete inverse here, or
//! an inner answer that is not one finite set, stays unsolved.

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, StandardDomain, SymbolOptions, Truth,
};

use crate::build::{self, mentions};
use crate::operation::Solver;
use crate::polynomial::{self, Polynomial};
use crate::value::{self, Case};

/// The fresh-symbol indices this method uses.
const INTEGER_PARAMETER: u32 = 0;
const STAND_IN: u32 = 1;
const REAL_STAND_IN: u32 = u32::MAX - 65;

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    solve_kernel(solver, form, unknown, depth, false)
}

pub(crate) fn solve_laurent(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    if let Some(cases) = cotangent_double_angle(solver, form, unknown, depth)? {
        return Ok(Some(cases));
    }
    solve_kernel(solver, form, unknown, depth, true)
}

/// On the common domain of `cot(u)` and `cot(2u)`, both `sin(u)`
/// and `cos(u)` are nonzero. Then `a cot(u) + b cot(2u) = 0`
/// is equivalent to `tan(u)^2 = (2a+b)/b`, but zero is excluded.
fn cotangent_double_angle(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    use BuiltinFunction as F;
    let ctx = solver.ctx;
    let Some(&[left, right]) = build::builtin_arguments(ctx, form, F::Add)? else {
        return Ok(None);
    };
    let (Some((u, a)), Some((v, b))) = (cotangent_term(ctx, left)?, cotangent_term(ctx, right)?)
    else {
        return Ok(None);
    };
    let two = build::integer(ctx, 2)?;
    let (u, a, b) = if build::multiply(ctx, &[two, u])? == v {
        (u, a, b)
    } else if build::multiply(ctx, &[two, v])? == u {
        (v, b, a)
    } else {
        return Ok(None);
    };
    if !is_real(ctx, u)? || !verin_core_functions::generator_guards(ctx, &[u], &[])?.is_empty() {
        return Ok(None);
    }
    let level = build::divide(
        ctx,
        build::add(ctx, &[build::multiply(ctx, &[two, a])?, b])?,
        b,
    )?;
    let Some(number) = build::rational_value(ctx, level)? else {
        return Ok(None);
    };
    if number.signum() <= 0 {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    // A positive finite tangent square excludes every pole of either cotangent.
    let tangent = ctx.construct_builtin(F::Tan, &[u])?;
    let residual = build::subtract(ctx, ctx.power(tangent, two)?, level)?;
    let fork = solver.for_arm();
    let cases = fork.solve(&[residual], &[unknown], depth + 1)?;
    // Fresh indices stay taken even when the cases can't be used.
    solver
        .next_integer_parameter
        .set(fork.next_integer_parameter.get());
    if !fork.definedness.borrow().is_empty() {
        return Ok(None);
    }
    for case in &cases {
        for part in value::union_parts(ctx, case.set)? {
            if value::is_unsolved(ctx, part)? {
                return Ok(None);
            }
        }
    }
    Ok(Some(cases))
}

/// Read a nonzero rational times `cos(u)/sin(u)`; do not cancel factors.
fn cotangent_term(ctx: &Ctx<'_>, term: Expr) -> Result<Option<(Expr, Expr)>, Error> {
    use BuiltinFunction as F;
    let mut cosine = None;
    let mut sine = None;
    let mut factors = Vec::new();
    let minus_one = build::integer(ctx, -1)?;
    for &factor in
        build::builtin_arguments(ctx, term, F::Multiply)?.unwrap_or(std::slice::from_ref(&term))
    {
        if let Some(&[u]) = build::builtin_arguments(ctx, factor, F::Cos)? {
            if cosine.replace(u).is_some() {
                return Ok(None);
            }
        } else if let Some(&[base, power]) = build::builtin_arguments(ctx, factor, F::Power)? {
            let Some(&[u]) = build::builtin_arguments(ctx, base, F::Sin)? else {
                return Ok(None);
            };
            if power != minus_one || sine.replace(u).is_some() {
                return Ok(None);
            }
        } else if build::rational_value(ctx, factor)?.is_some_and(|q| !q.is_zero()) {
            factors.push(factor);
        } else {
            return Ok(None);
        }
    }
    match (cosine, sine) {
        (Some(u), Some(v)) if u == v => Ok(Some((u, build::multiply(ctx, &factors)?))),
        _ => Ok(None),
    }
}

fn solve_kernel(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
    laurent: bool,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut kernels = Vec::new();
    if !collect_kernels(ctx, form, unknown, &mut kernels)? {
        return Ok(None);
    }
    let stand_in = ctx.fresh_symbol(STAND_IN, SymbolOptions::default())?;
    let (kernel, in_stand_in) = match kernels.as_slice() {
        [kernel] => (
            *kernel,
            verin_rewriting::substitute_exact(ctx, form, &[(*kernel, stand_in)])?,
        ),
        _ => match common_exponential(ctx, form, &kernels, stand_in)? {
            Some(found) => found,
            None => match pythagorean(ctx, form, &kernels, stand_in)? {
                Some(found) => found,
                None => return Ok(None),
            },
        },
    };
    let kernel = &kernel;
    if mentions(ctx, in_stand_in, &[unknown])? {
        return Ok(None);
    }
    let (numerator, p) = if laurent {
        let Some(found) = clear_kernel_poles(ctx, in_stand_in, stand_in)? else {
            return Ok(None);
        };
        found
    } else {
        let Some(p) = polynomial::read(ctx, in_stand_in, &[stand_in])? else {
            return Ok(None);
        };
        (in_stand_in, p)
    };
    // A real kernel takes no other value: only the real roots of a rational
    // polynomial have preimages. Inverting the others would leave order
    // conditions on numbers that are not real.
    let outer = if p.is_rational(ctx)? && is_real(ctx, *kernel)? {
        let real = ctx.fresh_symbol(
            REAL_STAND_IN,
            SymbolOptions {
                domain: Some(build::call(ctx, "Reals", &[])?),
                ..SymbolOptions::default()
            },
        )?;
        let numerator = verin_rewriting::substitute_exact(ctx, numerator, &[(stand_in, real)])?;
        crate::univariate::solve(solver, &[numerator], &[p], real, depth)?
    } else {
        crate::univariate::solve(solver, &[numerator], &[p], stand_in, depth)?
    };
    let mut prepared = Vec::with_capacity(outer.len());
    for case in outer {
        let mut roots = value::finite_members(ctx, case.set)?;
        if let (true, Some(values)) = (laurent, &mut roots) {
            let mut kept = Vec::with_capacity(values.len());
            for &value in values.iter() {
                match build::algebraic_zero(ctx, value)? {
                    Truth::True => {}
                    Truth::False => kept.push(value),
                    _ => return Ok(None),
                }
            }
            *values = kept;
        }
        prepared.push((case, roots));
    }
    let mut cases = Vec::new();
    for (case, roots) in prepared {
        let Some(values) = roots else {
            cases.push(Case {
                condition: case.condition,
                set: solver.unsolved_set(&[form], &[unknown])?,
            });
            continue;
        };
        // Each value's inverse cases, combined across values.
        let mut combined = vec![(case.condition, Vec::<Expr>::new())];
        for v in values {
            let inverted = invert(solver, *kernel, v, unknown, depth)?;
            let mut next = Vec::new();
            for (condition, sets) in &combined {
                for inner in &inverted {
                    if let Some(c) = build::conjunction(ctx, &[*condition, inner.condition])? {
                        let mut sets = sets.clone();
                        sets.push(inner.set);
                        next.push((c, sets));
                    }
                }
            }
            combined = next;
        }
        for (condition, sets) in combined {
            let mut parts = Vec::with_capacity(sets.len());
            for set in sets {
                if value::is_unsolved(ctx, set)? {
                    parts.push(solver.unsolved_set(&[form], &[unknown])?);
                } else {
                    parts.push(set);
                }
            }
            cases.push(Case {
                condition,
                set: value::union(ctx, &parts)?,
            });
        }
    }
    Ok(Some(cases))
}

/// Clear a power of the stand-in, but retain its pole (including a pole
/// cancelled by fraction normalization). Other denominators need a more
/// general root filter and do not enter this route.
fn clear_kernel_poles(
    ctx: &Ctx<'_>,
    expression: Expr,
    t: Expr,
) -> Result<Option<(Expr, Polynomial)>, Error> {
    let fraction = polynomial::fraction(ctx, expression)?;
    let mut excluded = vec![fraction.denominator];
    for guard in fraction.guards {
        let Some(&[left, right]) = build::builtin_arguments(ctx, guard, BuiltinFunction::NotEqual)?
        else {
            return Ok(None);
        };
        excluded.push(build::subtract(ctx, left, right)?);
    }
    let mut excludes_zero = false;
    for base in excluded {
        let Some(p) = polynomial::read(ctx, base, &[t])? else {
            return Ok(None);
        };
        let [(powers, coefficient)] = p.terms.as_slice() else {
            return Ok(None);
        };
        if !build::rational_value(ctx, *coefficient)?.is_some_and(|q| q.signum() != 0) {
            return Ok(None);
        }
        excludes_zero |= powers[0] != 0;
    }
    if !excludes_zero {
        return Ok(None);
    }
    Ok(polynomial::read(ctx, fraction.numerator, &[t])?.map(|p| (fraction.numerator, p)))
}

/// `sin(u)^2 = 1 - cos(u)^2`. Substitute the square, not `sin(u)`,
/// so no sign of the sine is chosen. If an unsquared sine remains, the
/// caller rejects the reduction because the unknown still appears.
fn pythagorean(
    ctx: &Ctx<'_>,
    form: Expr,
    kernels: &[Expr],
    t: Expr,
) -> Result<Option<(Expr, Expr)>, Error> {
    use BuiltinFunction as F;
    let &[a, b] = kernels else { return Ok(None) };
    let (sine, cosine) = if build::is_builtin(ctx, a, F::Sin)? {
        (a, b)
    } else {
        (b, a)
    };
    let Some(&[u]) = build::builtin_arguments(ctx, sine, F::Sin)? else {
        return Ok(None);
    };
    if build::builtin_arguments(ctx, cosine, F::Cos)? != Some(&[u][..])
        || !verin_core_functions::generator_guards(ctx, &[form], &[])?.is_empty()
    {
        return Ok(None);
    }
    let two = build::integer(ctx, 2)?;
    let square = ctx.power(sine, two)?;
    let complement = build::subtract(ctx, build::integer(ctx, 1)?, ctx.power(t, two)?)?;
    let polynomial =
        verin_rewriting::substitute_exact(ctx, form, &[(square, complement), (cosine, t)])?;
    Ok(Some((cosine, polynomial)))
}

/// Exponentials of integer multiples of one argument, `exp(kᵢ·u)`, as
/// powers of a stand-in `t = exp(u)`: `(exp(u), form in t)`, the form
/// multiplied by a power of `t` (never zero) when some `kᵢ` is negative.
fn common_exponential(
    ctx: &Ctx<'_>,
    form: Expr,
    kernels: &[Expr],
    stand_in: Expr,
) -> Result<Option<(Expr, Expr)>, Error> {
    let mut arguments = Vec::with_capacity(kernels.len());
    for &kernel in kernels {
        match build::builtin_arguments(ctx, kernel, BuiltinFunction::Exp)? {
            Some(&[argument]) => arguments.push(argument),
            _ => return Ok(None),
        }
    }
    let first = arguments[0];
    let mut ratios = Vec::with_capacity(arguments.len());
    for &argument in &arguments {
        let ratio = build::operation(
            ctx,
            "cancel",
            &[verin_kernel::Value::Expr(build::divide(
                ctx, argument, first,
            )?)],
        )?;
        // `cancel` keeps the guard `u ≠ 0` of `u/u`; only the value counts.
        let ratio = match ctx.view(ratio)? {
            NodeView::Guarded { value, .. } => value,
            _ => ratio,
        };
        let Some(ratio) = build::rational_value(ctx, ratio)? else {
            return Ok(None);
        };
        let (Some(numerator), Some(denominator)) =
            (ratio.numerator().to_i64(), ratio.denominator().to_i64())
        else {
            return Ok(None);
        };
        ratios.push((i128::from(numerator), i128::from(denominator)));
    }
    let gcd = |mut a: i128, mut b: i128| {
        a = a.abs();
        b = b.abs();
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    let numerators = ratios.iter().fold(0, |g, &(n, _)| gcd(g, n));
    let mut denominators = 1i128;
    for &(_, d) in &ratios {
        // Exponents that don't fit a machine word are out of reach anyway.
        denominators = match (denominators / gcd(denominators, d)).checked_mul(d) {
            Some(l) if i64::try_from(l).is_ok() => l,
            _ => return Ok(None),
        };
    }
    if numerators == 0 {
        return Ok(None);
    }
    let scale = build::divide(
        ctx,
        ctx.integer(Integer::from_i128(numerators))?,
        ctx.integer(Integer::from_i128(denominators))?,
    )?;
    let base = build::expand(ctx, build::multiply(ctx, &[first, scale])?)?;
    let mut replacements = Vec::with_capacity(kernels.len());
    let mut lowest = 0i64;
    for (&kernel, &(n, d)) in kernels.iter().zip(&ratios) {
        // Both factors fit i64, so the product fits i128.
        let Ok(power) = i64::try_from(n * (denominators / d) / numerators) else {
            return Ok(None);
        };
        lowest = lowest.min(power);
        replacements.push((kernel, ctx.power(stand_in, build::integer(ctx, power)?)?));
    }
    let mut in_stand_in = verin_rewriting::substitute_exact(ctx, form, &replacements)?;
    if lowest < 0 {
        let lift = ctx.power(stand_in, ctx.integer(Integer::from_i64(lowest).negate())?)?;
        in_stand_in = build::expand(ctx, build::multiply(ctx, &[in_stand_in, lift])?)?;
    }
    let kernel = ctx.construct_builtin(BuiltinFunction::Exp, &[base])?;
    Ok(Some((kernel, in_stand_in)))
}

/// Gathers the distinct calls mentioning `unknown` that are neither sums,
/// products, nor integer powers; `false` when `unknown` appears outside
/// them.
fn collect_kernels(
    ctx: &Ctx<'_>,
    e: Expr,
    unknown: Expr,
    kernels: &mut Vec<Expr>,
) -> Result<bool, Error> {
    if e == unknown {
        return Ok(false);
    }
    if !mentions(ctx, e, &[unknown])? {
        return Ok(true);
    }
    match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } => {
            let arithmetic = function == BuiltinFunction::Add.id()
                || function == BuiltinFunction::Multiply.id()
                || (function == BuiltinFunction::Power.id()
                    && matches!(ctx.view(arguments[1])?, NodeView::Integer(_)));
            if arithmetic {
                for &argument in arguments {
                    if !collect_kernels(ctx, argument, unknown, kernels)? {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            if !kernels.contains(&e) {
                kernels.push(e);
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

/// The cases of `kernel = v` solved for `unknown`.
fn invert(
    solver: &Solver<'_, '_>,
    kernel: Expr,
    v: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Vec<Case>, Error> {
    let ctx = solver.ctx;
    let unsolved = || -> Result<Vec<Case>, Error> {
        let equation = build::subtract(ctx, kernel, v)?;
        solver.unsolved(&[equation], &[unknown])
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(kernel)?
    else {
        return unsolved();
    };
    if function == BuiltinFunction::Magnitude.id() {
        return match magnitude_preimages(solver, arguments[0], v, unknown)? {
            Some(cases) => Ok(cases),
            None => unsolved(),
        };
    }
    let name = ctx
        .registry()
        .function_descriptor(function)
        .map(|d| d.name.clone())
        .unwrap_or_default();
    let u = arguments[0];
    let real = is_real(ctx, unknown)? && is_real(ctx, u)?;
    let n = ctx.fresh_symbol(
        INTEGER_PARAMETER,
        SymbolOptions {
            domain: Some(build::call(ctx, "Integers", &[])?),
            ..SymbolOptions::default()
        },
    )?;
    let zero = build::integer(ctx, 0)?;
    let one = build::integer(ctx, 1)?;
    let pi = build::call(ctx, "pi", &[])?;
    let i = build::call(ctx, "I", &[])?;
    let two_pi_n = build::multiply(ctx, &[build::integer(ctx, 2)?, pi, n])?;
    let pi_n = build::multiply(ctx, &[pi, n])?;
    let half_pi = build::divide(ctx, pi, build::integer(ctx, 2)?)?;
    let is = |value: i64| -> Result<bool, Error> {
        let target = build::integer(ctx, value)?;
        Ok(build::decide(ctx, build::equal(ctx, v, target)?)? == Truth::True)
    };
    // (condition, value of u, whether it ranges over n) per branch group.
    let mut branches: Vec<(Expr, Vec<(Expr, bool)>)> = Vec::new();
    let truth = build::truth(ctx, true)?;
    match name.as_str() {
        // An exponential is never zero, and log(0) is undefined.
        "exp" if is(0)? => branches.push((truth, Vec::new())),
        "exp" => {
            let nonzero = build::not_equal(ctx, v, zero)?;
            let log = ctx.construct_builtin(BuiltinFunction::Log, &[v])?;
            if real {
                let positive = ctx.construct_builtin(BuiltinFunction::Greater, &[v, zero])?;
                branches.push((positive, vec![(log, false)]));
                let other = ctx.construct_builtin(BuiltinFunction::Not, &[positive])?;
                branches.push((other, Vec::new()));
            } else {
                let shift = build::multiply(ctx, &[two_pi_n, i])?;
                branches.push((nonzero, vec![(build::add(ctx, &[log, shift])?, true)]));
                branches.push((build::equal(ctx, v, zero)?, Vec::new()));
            }
        }
        "log" => {
            if !is_real(ctx, v)? {
                return unsolved();
            }
            let exp = ctx.construct_builtin(BuiltinFunction::Exp, &[v])?;
            branches.push((truth, vec![(exp, false)]));
        }
        "sin" | "cos" => {
            let sine = name == "sin";
            if is(0)? {
                let base = if sine {
                    pi_n
                } else {
                    build::add(ctx, &[half_pi, pi_n])?
                };
                branches.push((truth, vec![(base, true)]));
            } else if is(1)? || is(-1)? {
                let at = match (sine, is(1)?) {
                    (true, true) => half_pi,
                    (true, false) => build::negate(ctx, half_pi)?,
                    (false, true) => zero,
                    (false, false) => pi,
                };
                branches.push((truth, vec![(build::add(ctx, &[at, two_pi_n])?, true)]));
            } else {
                let inverse = build::call(ctx, if sine { "arcsin" } else { "arccos" }, &[v])?;
                let second = if sine {
                    build::subtract(ctx, pi, inverse)?
                } else {
                    build::negate(ctx, inverse)?
                };
                let first = build::add(ctx, &[inverse, two_pi_n])?;
                let second = build::add(ctx, &[second, two_pi_n])?;
                let group = vec![(first, true), (second, true)];
                if real {
                    let minus_one = build::integer(ctx, -1)?;
                    let low =
                        ctx.construct_builtin(BuiltinFunction::GreaterOrEqual, &[v, minus_one])?;
                    let high = ctx.construct_builtin(BuiltinFunction::LessOrEqual, &[v, one])?;
                    let certify = |test| match build::decide(ctx, test)? {
                        Truth::Unknown | Truth::UnknownWith(_) => {
                            build::decide_real_order(ctx, test)
                        }
                        known => Ok(known),
                    };
                    match (certify(low)?, certify(high)?) {
                        (Truth::True, Truth::True) => branches.push((truth, group)),
                        (Truth::False, _) | (_, Truth::False) => branches.push((truth, Vec::new())),
                        _ => {
                            let inside =
                                ctx.construct_builtin(BuiltinFunction::And, &[low, high])?;
                            branches.push((inside, group));
                            let outside = ctx.construct_builtin(BuiltinFunction::Not, &[inside])?;
                            branches.push((outside, Vec::new()));
                        }
                    }
                } else {
                    branches.push((truth, group));
                }
            }
        }
        "tan" => {
            if !is_real(ctx, v)? {
                return unsolved();
            }
            let base = if is(0)? {
                pi_n
            } else {
                build::add(ctx, &[build::call(ctx, "arctan", &[v])?, pi_n])?
            };
            branches.push((truth, vec![(base, true)]));
        }
        "sinh" if real && is_real(ctx, v)? => {
            let inverse = build::call(ctx, "arsinh", &[v])?;
            branches.push((truth, vec![(inverse, false)]));
        }
        "cosh" if real && is_real(ctx, v)? => {
            let above = ctx.construct_builtin(BuiltinFunction::GreaterOrEqual, &[v, one])?;
            let mut preimages = Vec::new();
            match build::decide(ctx, above)? {
                Truth::True => {
                    let inverse = build::call(ctx, "arcosh", &[v])?;
                    preimages.push((inverse, false));
                    if !build::is_zero(ctx, inverse)? {
                        preimages.push((build::negate(ctx, inverse)?, false));
                    }
                }
                Truth::False => {}
                // Don't claim a real preimage when the inverse could be complex.
                _ => return unsolved(),
            }
            branches.push((truth, preimages));
        }
        // A finite complex tanh never equals ±1 either: solving in exp(2u)
        // gives a contradiction or would require a zero exponential.
        "tanh" if is(1)? || is(-1)? => {
            branches.push((truth, Vec::new()));
        }
        "tanh" if real && is_real(ctx, v)? => {
            let low =
                ctx.construct_builtin(BuiltinFunction::Greater, &[v, build::integer(ctx, -1)?])?;
            let high = ctx.construct_builtin(BuiltinFunction::Less, &[v, one])?;
            let inside = ctx.construct_builtin(BuiltinFunction::And, &[low, high])?;
            let preimages = match build::decide(ctx, inside)? {
                Truth::True => vec![(build::call(ctx, "artanh", &[v])?, false)],
                Truth::False => Vec::new(),
                _ => return unsolved(),
            };
            branches.push((truth, preimages));
        }
        _ => return unsolved(),
    }
    let mut cases = Vec::new();
    for (condition, group) in branches {
        let Some(condition) = build::conjunction(ctx, &[condition])? else {
            continue;
        };
        let mut sets = Vec::new();
        for (w, family) in group {
            match solve_argument(solver, u, w, unknown, depth)? {
                Some(members) => {
                    for member in members {
                        sets.push(if family {
                            value::image_set(ctx, member, &[n])?
                        } else {
                            value::finite_set(ctx, &[member])?
                        });
                    }
                }
                None => return unsolved(),
            }
        }
        cases.push(Case {
            condition,
            set: value::union(ctx, &sets)?,
        });
    }
    Ok(cases)
}

/// A negative magnitude has no preimage; a nonnegative magnitude of
/// a complex affine coordinate describes one point or an entire circle.
/// The parameter of a circle is real, not an extra free complex unknown.
fn magnitude_preimages(
    solver: &Solver<'_, '_>,
    argument: Expr,
    radius: Expr,
    unknown: Expr,
) -> Result<Option<Vec<Case>>, Error> {
    use crate::domain::{self, Domain};
    use BuiltinFunction as F;
    let ctx = solver.ctx;
    let Some(r) = build::rational_value(ctx, radius)? else {
        return Ok(None);
    };
    if r.signum() < 0 {
        return value::always(ctx, value::empty_set(ctx)?).map(Some);
    }
    if domain::of(ctx, unknown)? != Domain::Complexes
        || !verin_core_functions::generator_guards(ctx, &[argument], &[])?.is_empty()
    {
        return Ok(None);
    }
    let Some(p) = polynomial::read(ctx, argument, &[unknown])? else {
        return Ok(None);
    };
    if p.total_degree() != 1 || !p.is_rational(ctx)? {
        return Ok(None);
    }
    let offset = p.coefficient(ctx, &[0])?;
    let scale = p.coefficient(ctx, &[1])?;
    if r.is_zero() {
        let point = build::divide(ctx, build::negate(ctx, offset)?, scale)?;
        return value::always(ctx, value::finite_set(ctx, &[point])?).map(Some);
    }
    let index = solver.next_integer_parameter.get();
    let Some(next) = index.checked_add(1) else {
        return Ok(None);
    };
    let angle = ctx.fresh_symbol(
        index,
        SymbolOptions {
            domain: Some(build::call(ctx, "Reals", &[])?),
            ..Default::default()
        },
    )?;
    let cosine = ctx.construct_builtin(F::Cos, &[angle])?;
    let sine = ctx.construct_builtin(F::Sin, &[angle])?;
    let imaginary = build::multiply(ctx, &[build::call(ctx, "I", &[])?, sine])?;
    let point = build::multiply(ctx, &[radius, build::add(ctx, &[cosine, imaginary])?])?;
    let point = build::divide(ctx, build::subtract(ctx, point, offset)?, scale)?;
    let circle = value::image_set(ctx, point, &[angle])?;
    solver.next_integer_parameter.set(next);
    value::always(ctx, circle).map(Some)
}

/// The solutions of `u = w` for `unknown` when they form one finite set
/// for every parameter value.
fn solve_argument(
    solver: &Solver<'_, '_>,
    u: Expr,
    w: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Expr>>, Error> {
    let ctx = solver.ctx;
    if u == unknown {
        return Ok(Some(vec![w]));
    }
    // This is a fresh solve, not a walk down the input. Each inverse
    // can introduce another integer family and several new equations.
    // Stop the search with the original unsolved case, never a partial set.
    if depth >= 32 {
        return Ok(None);
    }
    let equation = build::subtract(ctx, u, w)?;
    let cases = solver.solve(&[equation], &[unknown], depth + 1)?;
    let [case] = cases.as_slice() else {
        return Ok(None);
    };
    if !build::is_builtin(ctx, case.condition, BuiltinFunction::True)? {
        return Ok(None);
    }
    value::finite_members(ctx, case.set)
}

fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .standard
        .contains(StandardDomain::REALS))
}
