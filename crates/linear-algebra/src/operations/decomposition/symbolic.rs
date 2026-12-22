//! Conditional exact factorizations over symbolic scalar entries. Branching
//! records a comparison, then replays only the selected path. Domain
//! requirements (for example a positive Cholesky pivot) are not alternatives.

mod diagonal;
mod eigen;
mod orthogonal;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Value};

use super::{CHOLESKY, LDL, LU, PCHOLESKY, PLDL, PLUQ, publish_factors};
use crate::matrix::{Dense, build};
use crate::operations::{
    invalid, matrix_argument, not_square, parameter_cases, spectral::singular,
};
use crate::symbolic::{
    cancel, divide, integer,
    reduction_cases::{boolean, conjunction, under},
    subtract,
};

pub(crate) const KINDS: &[(&str, &str, &str)] = &[
    (
        "cholesky",
        "cholesky_decomposition_cases",
        "cholesky_decomposition_deferred",
    ),
    (
        "eigen",
        "eigen_decomposition_cases",
        "eigen_decomposition_deferred",
    ),
    (
        "hessenberg",
        "hessenberg_decomposition_cases",
        "hessenberg_decomposition_deferred",
    ),
    (
        "jordan",
        "jordan_decomposition_cases",
        "jordan_decomposition_deferred",
    ),
    (
        "ldl",
        "ldl_decomposition_cases",
        "ldl_decomposition_deferred",
    ),
    ("lu", "lu_decomposition_cases", "lu_decomposition_deferred"),
    (
        "polar",
        "polar_decomposition_cases",
        "polar_decomposition_deferred",
    ),
    ("qr", "qr_decomposition_cases", "qr_decomposition_deferred"),
    (
        "rank",
        "rank_decomposition_cases",
        "rank_decomposition_deferred",
    ),
    (
        "schur",
        "schur_decomposition_cases",
        "schur_decomposition_deferred",
    ),
    (
        "svd",
        "svd_decomposition_cases",
        "svd_decomposition_deferred",
    ),
    (
        "smith",
        "smith_decomposition_cases",
        "smith_decomposition_deferred",
    ),
    (
        "hermite",
        "hermite_decomposition_cases",
        "hermite_decomposition_deferred",
    ),
];

#[derive(Debug)]
enum Stop {
    Split(Expr, Expr),
    Empty,
    Error(Error),
}

type Result<T> = std::result::Result<T, Stop>;

impl From<Error> for Stop {
    fn from(error: Error) -> Self {
        Self::Error(error)
    }
}

struct Branch<'a, 'w> {
    ctx: &'a Ctx<'w>,
    guards: Vec<Expr>,
    zero: Expr,
    one: Expr,
}

impl<'a, 'w> Branch<'a, 'w> {
    fn new(ctx: &'a Ctx<'w>, guards: Vec<Expr>) -> std::result::Result<Self, Error> {
        Ok(Self {
            ctx,
            guards,
            zero: integer(ctx, 0)?,
            one: integer(ctx, 1)?,
        })
    }

    fn check(&self) -> Result<()> {
        self.ctx.check().map_err(Error::from)?;
        Ok(())
    }

    fn consistent(&self, extra: Expr) -> Result<bool> {
        let conditions = conjunction(self.ctx, &[conjunction(self.ctx, &self.guards)?, extra])?;
        Ok(under(self.ctx, self.zero, conditions)?.is_some())
    }

    fn test(&self, yes: Expr, no: Expr) -> Result<bool> {
        match verin_core_functions::decide(self.ctx, yes)? {
            verin_kernel::Truth::True => return Ok(true),
            verin_kernel::Truth::False => return Ok(false),
            _ => {}
        }
        if self.guards.contains(&yes) {
            return Ok(true);
        }
        if self.guards.contains(&no) {
            return Ok(false);
        }
        let given = conjunction(self.ctx, &self.guards)?;
        let Some(refined) = under(self.ctx, yes, given)? else {
            return Err(Stop::Empty);
        };
        if let Some(b) = boolean(self.ctx, refined)? {
            return Ok(b);
        }
        if !self.consistent(yes)? {
            return Ok(false);
        }
        if !self.consistent(no)? {
            return Ok(true);
        }
        Err(Stop::Split(yes, no))
    }

    fn require(&mut self, condition: Expr) -> Result<()> {
        match verin_core_functions::decide(self.ctx, condition)? {
            verin_kernel::Truth::True => return Ok(()),
            verin_kernel::Truth::False => return Err(Stop::Empty),
            _ => {}
        }
        if self.guards.contains(&condition) {
            return Ok(());
        }
        if !self.consistent(condition)? {
            return Err(Stop::Empty);
        }
        self.guards.push(condition);
        Ok(())
    }

    fn nonzero(&self, e: Expr) -> Result<bool> {
        if e == self.zero {
            return Ok(false);
        }
        let facts = self.ctx.facts(e)?.bits;
        if facts.contains(verin_kernel::FactBits::NONZERO) {
            return Ok(true);
        }
        if facts.contains(verin_kernel::FactBits::ZERO) {
            return Ok(false);
        }
        self.test(
            self.ctx.construct_builtin(F::NotEqual, &[e, self.zero])?,
            self.ctx.construct_builtin(F::Equal, &[e, self.zero])?,
        )
    }

    fn conjugate(&self, e: Expr) -> Result<Expr> {
        let Value::Expr(value) = self.ctx.call_named("conjugate", &[Value::Expr(e)])? else {
            return Err(super::internal("conjugation did not return an expression").into());
        };
        Ok(value)
    }

    fn norm(&self, e: Expr) -> Result<Expr> {
        Ok(self.ctx.multiply(e, self.conjugate(e)?)?)
    }

    fn greater(&self, a: Expr, b: Expr) -> Result<bool> {
        self.test(
            self.ctx.construct_builtin(F::Greater, &[a, b])?,
            self.ctx.construct_builtin(F::LessOrEqual, &[a, b])?,
        )
    }

    fn greatest(
        &self,
        a: &Dense,
        mut best: (usize, usize),
        candidates: impl Iterator<Item = (usize, usize)>,
    ) -> Result<(usize, usize)> {
        let mut maximum = self.norm(a.entry(best.0, best.1))?;
        for (i, j) in candidates {
            self.check()?;
            if (i, j) == best {
                continue;
            }
            let score = self.norm(a.entry(i, j))?;
            if self.greater(score, maximum)? {
                maximum = score;
                best = (i, j);
            }
        }
        Ok(best)
    }

    fn normalized(&mut self, e: Expr) -> Result<Expr> {
        let (value, guards) = cancel(self.ctx, e)?;
        self.guards.extend(guards);
        Ok(value)
    }

    fn ratio(&mut self, a: Expr, b: Expr) -> Result<Expr> {
        self.normalized(divide(self.ctx, a, b)?)
    }

    fn subtract_product(&mut self, value: Expr, a: Expr, b: Expr) -> Result<Expr> {
        self.normalized(subtract(self.ctx, value, self.ctx.multiply(a, b)?)?)
    }

    fn identity(&self, n: usize) -> Dense {
        let mut a = Dense {
            rows: n,
            columns: n,
            entries: vec![self.zero; n * n],
        };
        for i in 0..n {
            set(&mut a, i, i, self.one);
        }
        a
    }

    fn permutation(&self, order: &[usize], transpose: bool) -> Dense {
        let n = order.len();
        let mut a = Dense {
            rows: n,
            columns: n,
            entries: vec![self.zero; n * n],
        };
        for (i, &j) in order.iter().enumerate() {
            let (r, c) = if transpose { (i, j) } else { (j, i) };
            set(&mut a, r, c, self.one);
        }
        a
    }

    fn publish(&self, head: &str, matrices: &[Dense]) -> Result<Expr> {
        if !self.guards.is_empty() && !self.consistent(self.ctx.construct_builtin(F::True, &[])?)? {
            return Err(Stop::Empty);
        }
        let values = matrices
            .iter()
            .map(|a| build(self.ctx, a.rows, a.columns, &a.entries))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let Value::Expr(result) = publish_factors(self.ctx, head, &values, &self.guards)? else {
            return Err(super::internal("symbolic decomposition returned a non-expression").into());
        };
        Ok(result)
    }
}

fn set(a: &mut Dense, i: usize, j: usize, value: Expr) {
    a.entries[i * a.columns + j] = value;
}

fn swap_rows(a: &mut Dense, i: usize, j: usize, columns: usize) {
    for k in 0..columns {
        a.entries.swap(i * a.columns + k, j * a.columns + k);
    }
}

fn swap_columns(a: &mut Dense, i: usize, j: usize) {
    for k in 0..a.rows {
        a.entries.swap(k * a.columns + i, k * a.columns + j);
    }
}

fn lu(branch: &mut Branch<'_, '_>, mut u: Dense, style: &str) -> Result<Expr> {
    let (m, n) = (u.rows, u.columns);
    let mut l = branch.identity(m);
    let mut rows: Vec<_> = (0..m).collect();
    let mut columns: Vec<_> = (0..n).collect();
    for k in 0..m.min(n) {
        branch.check()?;
        let row_max = |(i, j)| branch.greatest(&u, (i, j), (k..n).map(move |c| (i, c)));
        let column_max = |(i, j)| branch.greatest(&u, (i, j), (k..m).map(move |r| (r, j)));
        let full = || branch.greatest(&u, (k, k), (k..m).flat_map(|i| (k..n).map(move |j| (i, j))));
        let (r, c) = match style {
            "none" => (k, k),
            "partial" => column_max((k, k))?,
            "full" => full()?,
            "rook" => {
                let mut best = column_max((k, k))?;
                if !branch.nonzero(u.entry(best.0, best.1))? {
                    best = full()?;
                }
                // A consistent path moves only to strictly greater magnitudes.
                // Checking visited pivots also closes undecidable contradictory paths.
                let mut visited = Vec::new();
                loop {
                    if visited.contains(&best) {
                        return Err(Stop::Empty);
                    }
                    visited.push(best);
                    let next = column_max(row_max(best)?)?;
                    if next == best {
                        break best;
                    }
                    best = next;
                }
            }
            _ => return Err(invalid("pivoting", "LU uses none, partial, full, or rook").into()),
        };
        if !branch.nonzero(u.entry(r, c))? {
            for i in k + 1..m {
                if branch.nonzero(u.entry(i, k))? {
                    return Err(Stop::Empty);
                }
                set(&mut u, i, k, branch.zero);
            }
            continue;
        }
        swap_rows(&mut u, r, k, n);
        swap_rows(&mut l, r, k, k);
        rows.swap(r, k);
        swap_columns(&mut u, c, k);
        columns.swap(c, k);
        let pivot = u.entry(k, k);
        for i in k + 1..m {
            branch.check()?;
            let multiplier = branch.ratio(u.entry(i, k), pivot)?;
            set(&mut u, i, k, branch.zero);
            for j in k + 1..n {
                let value = branch.subtract_product(u.entry(i, j), multiplier, u.entry(k, j))?;
                set(&mut u, i, j, value);
            }
            set(&mut l, i, k, multiplier);
        }
    }
    let p = branch.permutation(&rows, false);
    if matches!(style, "full" | "rook") {
        branch.publish(PLUQ, &[p, l, u, branch.permutation(&columns, true)])
    } else {
        branch.publish(LU, &[p, l, u])
    }
}

fn symmetric_swap(a: &mut Dense, l: &mut Dense, order: &mut [usize], r: usize, s: usize, k: usize) {
    swap_rows(a, r, s, a.columns);
    swap_columns(a, r, s);
    swap_rows(l, r, s, k);
    order.swap(r, s);
}

fn ldl(branch: &mut Branch<'_, '_>, mut a: Dense, full: bool, cholesky: bool) -> Result<Expr> {
    let n = a.rows;
    for i in 0..n {
        for j in 0..=i {
            let symmetry = branch
                .ctx
                .construct_builtin(F::Equal, &[a.entry(i, j), branch.conjugate(a.entry(j, i))?])?;
            branch.require(symmetry)?;
        }
    }
    let mut l = branch.identity(n);
    let mut d = Dense {
        rows: n,
        columns: n,
        entries: vec![branch.zero; n * n],
    };
    let mut order: Vec<_> = (0..n).collect();
    let mut k = 0;
    while k < n {
        branch.check()?;
        if full {
            let (i, _) = branch.greatest(&a, (k, k), (k..n).map(|i| (i, i)))?;
            symmetric_swap(&mut a, &mut l, &mut order, i, k, k);
        }
        let scale = a.entry(k, k);
        if cholesky {
            branch.require(
                branch
                    .ctx
                    .construct_builtin(F::Greater, &[scale, branch.zero])?,
            )?;
        } else if !branch.nonzero(scale)? {
            if !full {
                for i in k + 1..n {
                    if branch.nonzero(a.entry(i, k))? {
                        return Err(Stop::Empty);
                    }
                }
                k += 1;
                continue;
            }
            let (i, j) = branch.greatest(
                &a,
                (k, k),
                (k..n).flat_map(|i| (i + 1..n).map(move |j| (i, j))),
            )?;
            if !branch.nonzero(a.entry(i, j))? {
                break;
            }
            symmetric_swap(&mut a, &mut l, &mut order, i, k, k);
            symmetric_swap(&mut a, &mut l, &mut order, j, k + 1, k);
            let (upper, lower) = (a.entry(k, k + 1), a.entry(k + 1, k));
            set(&mut d, k, k + 1, upper);
            set(&mut d, k + 1, k, lower);
            for i in k + 2..n {
                set(&mut l, i, k, branch.ratio(a.entry(i, k + 1), upper)?);
                set(&mut l, i, k + 1, branch.ratio(a.entry(i, k), lower)?);
            }
            for i in k + 2..n {
                for j in k + 2..=i {
                    let v = branch.subtract_product(
                        a.entry(i, j),
                        a.entry(i, k),
                        branch.conjugate(l.entry(j, k))?,
                    )?;
                    let v = branch.subtract_product(
                        v,
                        a.entry(i, k + 1),
                        branch.conjugate(l.entry(j, k + 1))?,
                    )?;
                    set(&mut a, i, j, v);
                    if i != j {
                        set(&mut a, j, i, branch.conjugate(v)?);
                    }
                }
            }
            k += 2;
            continue;
        }
        for i in k + 1..n {
            set(&mut l, i, k, branch.ratio(a.entry(i, k), scale)?);
        }
        for i in k + 1..n {
            for j in k + 1..=i {
                let v = branch.subtract_product(
                    a.entry(i, j),
                    a.entry(i, k),
                    branch.conjugate(l.entry(j, k))?,
                )?;
                set(&mut a, i, j, v);
                if i != j {
                    set(&mut a, j, i, branch.conjugate(v)?);
                }
            }
        }
        set(&mut d, k, k, scale);
        k += 1;
    }
    let p = branch.permutation(&order, false);
    if cholesky {
        for j in 0..n {
            let scale = singular::root(branch.ctx, d.entry(j, j))?;
            for i in j..n {
                let value = branch.ctx.multiply(l.entry(i, j), scale)?;
                set(&mut l, i, j, value);
            }
        }
        if full {
            branch.publish(PCHOLESKY, &[p, l])
        } else {
            branch.publish(CHOLESKY, &[l])
        }
    } else if full {
        branch.publish(PLDL, &[p, l, d])
    } else {
        branch.publish(LDL, &[l, d])
    }
}

pub(crate) fn cases(
    ctx: &Ctx<'_>,
    args: &[Value],
    take: usize,
) -> std::result::Result<Expr, Error> {
    let [_, Value::Text(kind), over, pivoting, full, side] = args else {
        return Err(invalid("kind", "expected a symbolic decomposition kind"));
    };
    if kind == "rank" {
        return super::rank_cases(ctx, args, take);
    }
    let Some((_, head, _)) = KINDS.iter().find(|row| row.0 == kind.as_str()) else {
        return Err(Error::new(
            ErrorKind::PrecisionNotReached,
            "no exact symbolic factorization for this kind",
        ));
    };
    let style = match pivoting {
        Value::Text(style) => style.as_str(),
        _ if kind == "lu" => "partial",
        _ => "none",
    };
    let (dense, guards) = matrix_argument(ctx, "decomposition", args, 0)?;
    if super::rational_matrix(ctx, &dense)?.is_some() {
        if let Value::Expr(value) = super::decompose(ctx, args)?
            && ctx.pending_operation(value)?.is_none()
        {
            return Ok(value);
        }
        return Err(Error::new(
            ErrorKind::PrecisionNotReached,
            "the specialized matrix has no supported exact decomposition",
        ));
    }
    if matches!(kind.as_str(), "eigen" | "jordan") {
        return eigen::cases(ctx, args, &dense, head, kind == "jordan", take);
    }
    if matches!(kind.as_str(), "cholesky" | "ldl" | "hessenberg") && !dense.is_square() {
        return Err(not_square(kind, &dense));
    }
    if matches!(kind.as_str(), "cholesky" | "ldl") && !matches!(style, "none" | "full") {
        return Err(invalid("pivoting", "choose none or full"));
    }
    let mut pending = vec![guards];
    let mut answers = Vec::new();
    while let Some(guards) = pending.pop() {
        ctx.check()?;
        let mut branch = Branch::new(ctx, guards)?;
        let result = match kind.as_str() {
            "lu" => lu(&mut branch, dense.clone(), style),
            "qr" => orthogonal::qr(
                &mut branch,
                &dense,
                matches!(full, Value::Bool(true)),
                style == "column",
            ),
            "hessenberg" => orthogonal::hessenberg(&mut branch, &dense),
            "polar" => diagonal::polar(
                &mut branch,
                &dense,
                matches!(side, Value::Text(side) if side == "left"),
            ),
            "schur" => diagonal::schur(&mut branch, &dense, over),
            "svd" => diagonal::svd(&mut branch, &dense, matches!(full, Value::Bool(true))),
            "hermite" | "smith" => Err(Error::new(
                ErrorKind::PrecisionNotReached,
                "integer normal forms require exact integer entries; select a specialization first",
            )
            .into()),
            _ => ldl(
                &mut branch,
                dense.clone(),
                style == "full",
                kind == "cholesky",
            ),
        };
        match result {
            Ok(answer) => {
                answers.push(answer);
                if answers.len() >= take {
                    break;
                }
            }
            Err(Stop::Split(yes, no)) => {
                let mut other = branch.guards.clone();
                other.push(no);
                pending.push(other);
                branch.guards.push(yes);
                pending.push(branch.guards);
            }
            Err(Stop::Empty) => {}
            Err(Stop::Error(e)) => return Err(e),
        }
    }
    parameter_cases::join_as(ctx, head, &answers)
}
