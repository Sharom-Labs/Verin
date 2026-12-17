//! Proposed `method="inverse"`: one equation in one unknown where the
//! unknown occurs only inside one function call `h(u)` (a kernel). The
//! equation is solved as a polynomial in a stand-in `t = h(u)`; each value
//! `t = v` is inverted with every branch (`exp(u) = v` gives
//! `u = log(v) + 2πⅈn` for a complex `u`, `u = log(v)` for a real `u` where
//! `v > 0`), and `u = w` is solved for the unknown. Families range over a
//! fresh integer symbol `n`. A kernel without a complete inverse here, or
//! an inner answer that is not one finite set, stays unsolved.

use cedar_kernel::{
    BuiltinFunction, Ctx, Error, Expr, NodeView, StandardDomain, SymbolOptions, Truth,
};

use crate::build::{self, mentions};
use crate::operation::Solver;
use crate::value::{self, Case};

/// The fresh-symbol indices this method uses.
const INTEGER_PARAMETER: u32 = 0;
const STAND_IN: u32 = 1;

pub(crate) fn solve(
    solver: &Solver<'_, '_>,
    form: Expr,
    unknown: Expr,
    depth: u32,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let mut kernels = Vec::new();
    if !collect_kernels(ctx, form, unknown, &mut kernels)? {
        return Ok(None);
    }
    let [kernel] = kernels.as_slice() else {
        return Ok(None);
    };
    let stand_in = ctx.fresh_symbol(STAND_IN, SymbolOptions::default())?;
    let in_stand_in = cedar_rewriting::substitute_exact(ctx, form, &[(*kernel, stand_in)])?;
    if mentions(ctx, in_stand_in, &[unknown])? {
        return Ok(None);
    }
    let Some(p) = crate::polynomial::read(ctx, in_stand_in, &[stand_in])? else {
        return Ok(None);
    };
    let outer = crate::univariate::solve(solver, &[in_stand_in], &[p], stand_in, depth)?;
    let mut cases = Vec::new();
    for case in outer {
        let Some(values) = value::finite_members(ctx, case.set)? else {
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
                    let inside = ctx.construct_builtin(BuiltinFunction::And, &[low, high])?;
                    branches.push((inside, group));
                    let outside = ctx.construct_builtin(BuiltinFunction::Not, &[inside])?;
                    branches.push((outside, Vec::new()));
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
