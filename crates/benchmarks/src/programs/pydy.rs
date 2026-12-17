//! SymPy's benchmark suite, `benchmarks/solve.py` (`PyDyExample`,
//! `TimeMatrixSolvePyDyFast` and `TimeMatrixSolvePyDySlow`): solving the
//! equations of motion `M x = F` of PyDy's `n`-link pendulum on a cart.
//!
//! The suite writes `M` and `F` out for `n = 1, 2, 3`; [`system`] builds
//! them from their description instead (cart position and link angles `qᵢ`,
//! speeds `uᵢ`, and the force `F`, all undefined functions of `t`; masses
//! `m0` (cart) to `mn`, lengths `l0` to `l(n-1)`, gravity `g`):
//!
//! - `M[0][0] = m0 + ... + mn`; `M[0][j] = M[j][0] = Σ_{k≥j} -l(j-1)·mk·sin(qj)`;
//!   `M[i][i] = Σ_{k≥i} l(i-1)²·mk`; for `i ≠ j`,
//!   `M[i][j] = Σ_{k≥max(i,j)} l(a-1)·l(b-1)·mk·(sin(qa)·sin(qb) + cos(qa)·cos(qb))`
//!   with `a = min(i, j)`, `b = max(i, j)`;
//! - `F[0] = Σ_i Σ_{k≥i} l(i-1)·mk·ui²·cos(qi) + F(t)`;
//!   `F[k] = Σ_{j≥k} -g·l(k-1)·mj·cos(qk)` plus, for each `i ≠ k` and
//!   `j ≥ max(i, k)`, `l(a-1)·l(b-1)·mj·(sin(qi)·cos(qk) - sin(qk)·cos(qi))·ui²`.
//!
//! Every solve method of the original (`LUsolve`, `cholesky_solve`,
//! `LDLsolve`, `linsolve`, and `solve` of `M·x - F`) is one Cedar
//! `linear_solve`: the unique solution, guarded by `det M ≠ 0`.

use cedar::*;

use super::{function, integer, symbol, text};
use crate::session::{Program, Session};

/// `M` and `F` for `n` links.
fn system(ctx: &Ctx<'_>, n: usize) -> Result<(Expr, Expr), Error> {
    let t = symbol(ctx, "t")?;
    let call = |name: &str| -> Result<Expr, Error> { ctx.apply(function(ctx, name)?, &[t]) };
    let mass = |k: usize| symbol(ctx, &format!("m{k}"));
    let length = |k: usize| symbol(ctx, &format!("l{k}"));
    let mut sines = vec![integer(ctx, 0)?];
    let mut cosines = vec![integer(ctx, 0)?];
    let mut speeds = vec![integer(ctx, 0)?];
    for i in 1..=n {
        let angle = call(&format!("q{i}"))?;
        sines.push(ctx.construct_builtin(BuiltinFunction::Sin, &[angle])?);
        cosines.push(ctx.construct_builtin(BuiltinFunction::Cos, &[angle])?);
        speeds.push(call(&format!("u{i}"))?);
    }
    let minus_one = integer(ctx, -1)?;
    let two = integer(ctx, 2)?;
    let product = |factors: &[Expr]| ctx.construct_builtin(BuiltinFunction::Multiply, factors);
    let sum = |terms: &[Expr]| match terms {
        [only] => Ok(*only),
        _ => ctx.construct_builtin(BuiltinFunction::Add, terms),
    };
    let size = n + 1;
    let mut m = vec![vec![integer(ctx, 0)?; size]; size];
    m[0][0] = sum(&(0..=n).map(mass).collect::<Result<Vec<_>, _>>()?)?;
    for j in 1..=n {
        let mut terms = Vec::new();
        for k in j..=n {
            terms.push(product(&[minus_one, length(j - 1)?, mass(k)?, sines[j]])?);
        }
        m[0][j] = sum(&terms)?;
        m[j][0] = m[0][j];
    }
    for (i, row) in m.iter_mut().enumerate().skip(1) {
        for (j, entry) in row.iter_mut().enumerate().skip(1) {
            let (a, b) = (i.min(j), i.max(j));
            let mut terms = Vec::new();
            for k in b..=n {
                terms.push(if i == j {
                    product(&[ctx.power(length(i - 1)?, two)?, mass(k)?])?
                } else {
                    let angle = sum(&[
                        product(&[sines[a], sines[b]])?,
                        product(&[cosines[a], cosines[b]])?,
                    ])?;
                    product(&[length(a - 1)?, length(b - 1)?, mass(k)?, angle])?
                });
            }
            *entry = sum(&terms)?;
        }
    }
    let mut f = Vec::with_capacity(size);
    let mut first = Vec::new();
    for i in 1..=n {
        for k in i..=n {
            first.push(product(&[
                length(i - 1)?,
                mass(k)?,
                ctx.power(speeds[i], two)?,
                cosines[i],
            ])?);
        }
    }
    first.push(call("F")?);
    f.push(vec![sum(&first)?]);
    let g = symbol(ctx, "g")?;
    for k in 1..=n {
        let mut terms = Vec::new();
        for j in k..=n {
            terms.push(product(&[
                minus_one,
                g,
                length(k - 1)?,
                mass(j)?,
                cosines[k],
            ])?);
        }
        for i in (1..=n).filter(|&i| i != k) {
            let (a, b) = (i.min(k), i.max(k));
            let difference = sum(&[
                product(&[sines[i], cosines[k]])?,
                product(&[minus_one, sines[k], cosines[i]])?,
            ])?;
            for j in b..=n {
                terms.push(product(&[
                    length(a - 1)?,
                    length(b - 1)?,
                    mass(j)?,
                    difference,
                    ctx.power(speeds[i], two)?,
                ])?);
            }
        }
        f.push(vec![sum(&terms)?]);
    }
    Ok((
        ctx.matrix(&m, MatrixOptions::default())?,
        ctx.matrix(&f, MatrixOptions::default())?,
    ))
}

fn solve(session: &Session<'_, '_>, n: usize) -> Result<String, Error> {
    let ctx = session.ctx();
    let (m, f) = system(ctx, n)?;
    let result = session.measure(|| ctx.linear_solve(m, f, LinearSolveOptions::default()))?;
    text(ctx, ctx.force(result)?)
}

pub fn solve_one_link(session: &Session<'_, '_>) -> Result<String, Error> {
    solve(session, 1)
}

pub fn solve_two_links(session: &Session<'_, '_>) -> Result<String, Error> {
    solve(session, 2)
}

pub fn solve_three_links(session: &Session<'_, '_>) -> Result<String, Error> {
    solve(session, 3)
}

/// The programs by workload id.
pub(crate) fn programs() -> Vec<(String, Program)> {
    const SOLVE: &str = "sympy-bench:benchmarks.solve:";
    let list: [(&str, Program); 7] = [
        ("TimeMatrixSolvePyDyFast.time_LUsolve[0]", solve_one_link),
        ("TimeMatrixSolvePyDyFast.time_LUsolve[1]", solve_two_links),
        ("TimeMatrixSolvePyDyFast.time_LUsolve[2]", solve_three_links),
        (
            "TimeMatrixSolvePyDySlow.time_cholesky_solve[0]",
            solve_one_link,
        ),
        ("TimeMatrixSolvePyDySlow.time_LDLsolve[0]", solve_one_link),
        ("TimeMatrixSolvePyDySlow.time_linsolve[0]", solve_one_link),
        ("TimeMatrixSolvePyDySlow.time_solve[0]", solve_one_link),
    ];
    list.iter()
        .map(|&(id, program)| (format!("{SOLVE}{id}"), program))
        .collect()
}
