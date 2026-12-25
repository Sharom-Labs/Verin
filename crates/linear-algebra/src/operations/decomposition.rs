//! Dispatch, factor observation, and solves shared by matrix decompositions.

pub(super) mod symbolic;

use verin_kernel::{
    Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational, StaticNotation, StaticNotations,
    Value,
};

use super::{
    from_rational, invalid, matrix_argument, not_square, rational_expression, rational_matrix,
    spectral::{
        self,
        singular::{self, Singular},
    },
};
use crate::exact::{
    integer_forms::{self, IntMatrix},
    orthogonal,
    rational::{self, RationalMatrix},
    triangular::{self, LuPivot},
};
use crate::matrix::{build, split_guards, with_guards};

const LU: &str = "lu_decomposition";
const PLUQ: &str = "pluq_decomposition";
const LDL: &str = "ldl_decomposition";
const PLDL: &str = "pldl_decomposition";

const RANK: &str = "rank_decomposition";
const QR: &str = "qr_decomposition";
const QRP: &str = "qrp_decomposition";
const CHOLESKY: &str = "cholesky_decomposition";
const PCHOLESKY: &str = "p_cholesky_decomposition";
const SMITH: &str = "smith_decomposition";
const HERMITE: &str = "hermite_decomposition";
const HESSENBERG: &str = "hessenberg_decomposition";
const SCHUR: &str = "schur_decomposition";
const SVD: &str = "svd_decomposition";
const POLAR: &str = "polar_decomposition";
const LEFT_POLAR: &str = "left_polar_decomposition";

static ROWS: [StaticNotation; 20] = [
    StaticNotation::head(CHOLESKY, 1),
    StaticNotation::operation("decomposition", decompose, 0),
    StaticNotation::operation("decomposition.factor", factor, 1),
    StaticNotation::operation("decomposition.kind_of", kind, 1),
    StaticNotation::operation("decomposition.solve", solve, 1),
    StaticNotation::head(HERMITE, 2),
    StaticNotation::head(HESSENBERG, 2),
    StaticNotation::head(LDL, 2),
    StaticNotation::head(LEFT_POLAR, 2),
    StaticNotation::head(LU, 3),
    StaticNotation::head(PCHOLESKY, 2),
    StaticNotation::head(PLDL, 3),
    StaticNotation::head(PLUQ, 4),
    StaticNotation::head(POLAR, 2),
    StaticNotation::head(QR, 2),
    StaticNotation::head(QRP, 3),
    StaticNotation::head(RANK, 2),
    StaticNotation::head(SCHUR, 2),
    StaticNotation::head(SMITH, 3),
    StaticNotation::head(SVD, 3),
];
pub(crate) const NOTATIONS: StaticNotations = StaticNotations::new(&ROWS);

fn decompose(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let [matrix, Value::Text(kind), over, pivoting, full, side] = args else {
        return Err(invalid("kind", "choose a matrix decomposition kind"));
    };
    let Some(&(kind, _, deferred)) = symbolic::KINDS.iter().find(|row| row.0 == kind) else {
        let choices = symbolic::KINDS.iter().map(|&(name, _, _)| name);
        let mut message = format!("there is no matrix decomposition kind {kind:?}");
        if let Some(nearest) =
            verin_kernel::Registry::suggest_choices(kind, choices.clone()).first()
        {
            message.push_str(&format!("; did you mean {nearest:?}?"));
        } else {
            message.push('.');
        }
        message.push_str(&format!(
            " The kinds are {}.",
            choices.collect::<Vec<_>>().join(", ")
        ));
        return Err(invalid("kind", message));
    };
    let full = match full {
        Value::Nothing => false,
        Value::Bool(full) if matches!(kind, "qr" | "svd") => *full,
        _ => return Err(invalid("full", "this decomposition does not use full")),
    };
    let left = match side {
        Value::Nothing => false,
        Value::Text(side) if kind == "polar" => match side.as_str() {
            "left" => true,
            "right" => false,
            _ => return Err(invalid("side", "polar uses left or right")),
        },
        _ => return Err(invalid("side", "this decomposition does not use side")),
    };
    if matches!(kind, "eigen" | "jordan") {
        if !matches!(pivoting, Value::Nothing) {
            return Err(invalid(
                "pivoting",
                "this decomposition does not use pivoting",
            ));
        }
        let (dense, _) = matrix_argument(ctx, "decomposition", args, 0)?;
        if !dense.is_square() {
            return Err(not_square(kind, &dense));
        }
        let jordan = kind == "jordan";
        if !dense.entries.iter().all(|&e| {
            matches!(
                ctx.view(e),
                Ok(NodeView::Integer(_) | NodeView::Rational(_))
            )
        }) {
            spectral::real_domain(ctx, over)?;
            return defer_cases(ctx, args, deferred);
        }
        return spectral::decompose(ctx, matrix, over, jordan);
    }
    if kind != "schur" && !matches!(over, Value::Nothing) {
        return Err(invalid("over", "this decomposition does not use over"));
    }
    let pivoting = match pivoting {
        Value::Nothing => None,
        Value::Text(choice) => Some(choice.as_str()),
        _ => return Err(invalid("pivoting", "expected a pivot strategy")),
    };
    let (dense, guards) = matrix_argument(ctx, "decomposition", args, 0)?;
    if matches!(kind, "hessenberg" | "schur" | "polar" | "svd") {
        if pivoting.is_some() {
            return Err(invalid(
                "pivoting",
                "this decomposition does not use pivoting",
            ));
        }
        if matches!(kind, "hessenberg" | "schur") && !dense.is_square() {
            return Err(not_square(kind, &dense));
        }
        let real = kind == "schur" && spectral::real_domain(ctx, over)?;
        let Some(a) = rational_matrix(ctx, &dense)? else {
            return defer_cases(ctx, args, deferred);
        };
        let result = match kind {
            "hessenberg" => hessenberg(ctx, &a, &guards),
            "schur" => {
                if (0..a.rows).all(|i| (0..i).all(|j| a.get(i, j).is_zero())) {
                    publish(ctx, SCHUR, &[RationalMatrix::identity(a.rows), a], &guards)
                } else {
                    let source = split_guards(
                        ctx,
                        ctx.force(super::expression("decomposition", args, 0)?)?,
                    )?
                    .0;
                    spectral::schur::decompose(ctx, source, real)
                        .and_then(|factors| publish_factors(ctx, SCHUR, &factors, &guards))
                }
            }
            "polar" => polar(ctx, &a, left, &guards),
            _ => svd(ctx, &a, full, &guards),
        };
        return match result {
            Err(error)
                if matches!(
                    error.kind,
                    ErrorKind::PrecisionNotReached | ErrorKind::SolutionNotFound
                ) =>
            {
                unevaluated(ctx, args)
            }
            other => other,
        };
    }
    let Some(a) = rational_matrix(ctx, &dense)? else {
        let supported = match kind {
            "rank" | "smith" | "hermite" => pivoting.is_none(),
            "qr" => matches!(pivoting, None | Some("none" | "column")),
            "lu" => matches!(pivoting, None | Some("none" | "partial" | "full" | "rook")),
            _ => matches!(pivoting, None | Some("none" | "full")),
        };
        if !supported {
            return Err(invalid(
                "pivoting",
                "this decomposition does not use that pivot strategy",
            ));
        }
        if matches!(kind, "ldl" | "cholesky") && !dense.is_square() {
            return Err(not_square(kind, &dense));
        }
        return defer_cases(ctx, args, deferred);
    };
    match kind {
        "lu" => {
            let pivot = match pivoting {
                None | Some("partial") => LuPivot::Partial,
                Some("none") => LuPivot::None,
                Some("full") => LuPivot::Full,
                Some("rook") => LuPivot::Rook,
                _ => return Err(invalid("pivoting", "LU uses none, partial, full, or rook")),
            };
            let lu = triangular::lu(a, pivot, ctx.run())?;
            if let Some(q) = lu.q {
                publish(ctx, PLUQ, &[lu.p, lu.l, lu.u, q], &guards)
            } else {
                publish(ctx, LU, &[lu.p, lu.l, lu.u], &guards)
            }
        }
        "ldl" => {
            let pivot = match pivoting {
                None | Some("none") => false,
                Some("full") => true,
                _ => {
                    return Err(invalid(
                        "pivoting",
                        "LDL uses none or full symmetric pivoting",
                    ));
                }
            };
            if !dense.is_square() {
                return Err(not_square("LDL", &dense));
            }
            let ldl = triangular::ldl(a, pivot, ctx.run())?;
            if let Some(p) = ldl.p {
                publish(ctx, PLDL, &[p, ldl.l, ldl.d], &guards)
            } else {
                publish(ctx, LDL, &[ldl.l, ldl.d], &guards)
            }
        }
        "rank" => {
            if pivoting.is_some() {
                return Err(invalid(
                    "pivoting",
                    "rank decomposition does not use pivoting",
                ));
            }
            let reduction = rational::row_reduce(&a, false, ctx.run())?;
            let k = reduction.pivots.len();
            let mut c = RationalMatrix::zeros(a.rows, k);
            for (j, &source) in reduction.pivots.iter().enumerate() {
                for i in 0..a.rows {
                    c.set(i, j, a.get(i, source).clone());
                }
            }
            let f = RationalMatrix {
                rows: k,
                columns: a.columns,
                entries: reduction
                    .reduced
                    .entries
                    .into_iter()
                    .take(k * a.columns)
                    .collect(),
            };
            publish(ctx, RANK, &[c, f], &guards)
        }
        "qr" => {
            let pivot = match pivoting {
                None | Some("none") => false,
                Some("column") => true,
                _ => return Err(invalid("pivoting", "QR uses none or column pivoting")),
            };
            qr(ctx, &a, full, pivot, &guards)
        }
        "cholesky" => {
            if !dense.is_square() {
                return Err(not_square("Cholesky", &dense));
            }
            let pivot = match pivoting {
                None | Some("none") => false,
                Some("full") => true,
                _ => {
                    return Err(invalid(
                        "pivoting",
                        "Cholesky uses none or full symmetric pivoting",
                    ));
                }
            };
            cholesky(ctx, a, pivot, &guards)
        }
        "smith" | "hermite" => {
            if pivoting.is_some() {
                return Err(invalid(
                    "pivoting",
                    "integer normal forms do not take a pivot strategy",
                ));
            }
            if a.entries.iter().any(|x| !x.is_integer()) {
                return Err(invalid(
                    "matrix",
                    "Smith and Hermite forms require integer entries",
                ));
            }
            let integer = IntMatrix {
                rows: a.rows,
                columns: a.columns,
                entries: a.entries.iter().map(|x| x.numerator().clone()).collect(),
            };
            if kind == "smith" {
                publish_integer(
                    ctx,
                    SMITH,
                    integer_forms::smith(integer, ctx.run())?,
                    &guards,
                )
            } else {
                publish_integer(
                    ctx,
                    HERMITE,
                    integer_forms::hermite(integer, ctx.run())?,
                    &guards,
                )
            }
        }
        _ => Err(internal(
            "a declared matrix decomposition kind has no implementation",
        )),
    }
}

fn internal(message: &str) -> Error {
    Error::new(ErrorKind::Internal, message)
}

fn publish(
    ctx: &Ctx<'_>,
    head: &str,
    factors: &[RationalMatrix],
    guards: &[Expr],
) -> Result<Value, Error> {
    let factors = factors
        .iter()
        .map(|m| from_rational(ctx, m))
        .collect::<Result<Vec<_>, _>>()?;
    publish_factors(ctx, head, &factors, guards)
}

fn publish_factors(
    ctx: &Ctx<'_>,
    head: &str,
    factors: &[Expr],
    guards: &[Expr],
) -> Result<Value, Error> {
    let function = ctx
        .registry()
        .function(head)
        .ok_or_else(|| internal("missing decomposition result constructor"))?;
    Ok(Value::Expr(with_guards(
        ctx,
        ctx.construct(function, factors)?,
        guards,
    )?))
}

pub(crate) fn rank_cases(ctx: &Ctx<'_>, args: &[Value], take: usize) -> Result<Expr, Error> {
    let (dense, guards) = matrix_argument(ctx, "decomposition", args, 0)?;
    let cases = crate::symbolic::reduction_cases::reduce_cases(ctx, &dense, &guards, take)?;
    let mut values = Vec::with_capacity(cases.len());
    for case in cases {
        let rank = case.pivots.len();
        let columns = (0..dense.rows)
            .flat_map(|i| case.pivots.iter().map(move |&j| (i, j)))
            .map(|(i, j)| dense.entry(i, j))
            .collect::<Vec<_>>();
        let c = build(ctx, dense.rows, rank, &columns)?;
        let f = build(
            ctx,
            rank,
            dense.columns,
            &case.reduced[..rank * dense.columns],
        )?;
        let Value::Expr(decomposition) = publish_factors(ctx, RANK, &[c, f], &case.guards)? else {
            return Err(internal("rank decomposition returned a non-expression"));
        };
        values.push(decomposition);
    }
    super::parameter_cases::join_as(ctx, "rank_decomposition_cases", &values)
}

fn parts<'a>(ctx: &Ctx<'a>, args: &[Value]) -> Result<(&'a str, &'a [Expr], Vec<Expr>), Error> {
    let bad = || invalid("decomposition", "expected a matrix decomposition");
    let Some(Value::Expr(value)) = args.first() else {
        return Err(bad());
    };
    let (value, guards) = super::parameter_cases::single(ctx, *value)?;
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Err(bad());
    };
    let head = ctx
        .registry()
        .function_descriptor(function)
        .ok_or_else(bad)?;
    Ok((&head.name, arguments, guards))
}

fn kind(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let bad = || invalid("decomposition", "expected a matrix decomposition");
    let [Value::Expr(answer)] = args else {
        return Err(bad());
    };
    // Do not select or compute a case to read the result's kind.
    let (answer, _) = split_guards(ctx, *answer)?;
    let NodeView::Call { function, .. } = ctx.view(answer)? else {
        return Err(bad());
    };
    let head = &ctx
        .registry()
        .function_descriptor(function)
        .ok_or_else(bad)?
        .name;
    let kind = match head.as_str() {
        PLUQ => "lu",
        PLDL => "ldl",
        QRP => "qr",
        PCHOLESKY => "cholesky",
        LEFT_POLAR => "polar",
        name => symbolic::KINDS
            .iter()
            .find_map(|&(kind, cases, deferred)| {
                (name == cases
                    || name == deferred
                    || name.strip_suffix("_decomposition") == Some(kind))
                .then_some(kind)
            })
            .ok_or_else(bad)?,
    };
    Ok(Value::Text(kind.into()))
}

fn factor(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (head, factors, guards) = parts(ctx, args)?;
    let Some(Value::Text(letter)) = args.get(1) else {
        return Err(invalid("factor", "expected a factor letter"));
    };
    let letters: &[&str] = match head {
        "eigen_decomposition" => &["V", "D"],
        "jordan_decomposition" => &["P", "J"],
        LU => &["P", "L", "U"],
        PLUQ => &["P", "L", "U", "Q"],
        LDL => &["L", "D"],
        PLDL => &["P", "L", "D"],
        RANK => &["C", "F"],
        QR => &["Q", "R"],
        QRP => &["Q", "R", "P"],
        CHOLESKY => &["L"],
        PCHOLESKY => &["P", "L"],
        SMITH => &["U", "S", "V"],
        HERMITE => &["U", "H"],
        HESSENBERG => &["Q", "H"],
        SCHUR => &["Q", "T"],
        POLAR | LEFT_POLAR => &["U", "P"],
        SVD => &["U", "S", "V"],
        _ => return Err(invalid("decomposition", "expected a matrix decomposition")),
    };
    let index = letters
        .iter()
        .position(|name| *name == letter)
        .ok_or_else(|| {
            invalid(
                "factor",
                format!("this decomposition has no {letter} factor"),
            )
        })?;
    let result = factors
        .get(index)
        .ok_or_else(|| internal("missing decomposition factor"))?;
    Ok(Value::Expr(with_guards(ctx, *result, &guards)?))
}

fn solve(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let (head, factors, mut guards) = parts(ctx, args)?;
    let Some(Value::Expr(b)) = args.get(1) else {
        return Err(invalid("right_side", "expected a right-side matrix"));
    };
    let solve = |a, b| call_matrix(ctx, "linear_solve", &[a, b]);
    let multiply = |a, b| call_matrix(ctx, "matrix_multiply", &[a, b]);
    let transpose = |a| call_matrix(ctx, "transpose", &[a]);
    let x = match (head, factors) {
        ("eigen_decomposition" | "jordan_decomposition", &[p, j]) => {
            multiply(p, solve(j, solve(p, *b)?)?)?
        }
        (LU | PLUQ, [p, l, u, rest @ ..]) => {
            let x = solve(*u, solve(*l, multiply(transpose(*p)?, *b)?)?)?;
            match rest {
                [q] => multiply(transpose(*q)?, x)?,
                _ => x,
            }
        }
        (LDL, &[l, d]) => solve(adjoint(ctx, l)?, solve(d, solve(l, *b)?)?)?,
        (PLDL, &[p, l, d]) => {
            let y = multiply(transpose(p)?, *b)?;
            multiply(p, solve(adjoint(ctx, l)?, solve(d, solve(l, y)?)?)?)?
        }
        (RANK | QR, &[q, r]) => solve(r, solve(q, *b)?)?,
        (QRP, &[q, r, p]) => multiply(p, solve(r, solve(q, *b)?)?)?,
        (CHOLESKY, &[l]) => solve(adjoint(ctx, l)?, solve(l, *b)?)?,
        (PCHOLESKY, &[p, l]) => {
            let y = multiply(transpose(p)?, *b)?;
            multiply(p, solve(adjoint(ctx, l)?, solve(l, y)?)?)?
        }
        (SMITH, &[u, s, v]) => multiply(v, solve(s, multiply(u, *b)?)?)?,
        (HERMITE, &[u, h]) => solve(h, multiply(u, *b)?)?,
        (HESSENBERG, &[q, h]) => multiply(q, solve(h, multiply(adjoint(ctx, q)?, *b)?)?)?,
        (SCHUR, &[q, t]) => multiply(q, solve(t, multiply(adjoint(ctx, q)?, *b)?)?)?,
        (SVD, &[u, s, v]) => {
            // Solving with U checks that b is in its range even for reduced
            // tall SVD. With thin V, keep the free directions in ker(Vᴴ).
            let u_rows = crate::matrix::explicit_rows(ctx, "decomposition.solve", u)?;
            let y = if u_rows.len() == u_rows.columns {
                multiply(adjoint(ctx, u)?, *b)?
            } else {
                solve(u, *b)?
            };
            let v_rows = crate::matrix::explicit_rows(ctx, "decomposition.solve", v)?;
            if v_rows.len() == v_rows.columns {
                multiply(v, solve(s, y)?)?
            } else {
                solve(multiply(s, adjoint(ctx, v)?)?, y)?
            }
        }
        (POLAR, &[u, p]) => {
            // On range(P), U is an isometry with inverse Uᴴ. Checking
            // U z = b first excludes inconsistent right sides instead of
            // silently returning a least-squares answer.
            let (_, conditions) = split_guards(ctx, solve(u, *b)?)?;
            guards.extend(conditions);
            solve(p, multiply(adjoint(ctx, u)?, *b)?)?
        }
        (LEFT_POLAR, &[u, p]) => {
            // Project any solution of P y = b onto range(U) = range(P).
            // This removes only ker(P); the final solve preserves ker(U).
            let y = solve(p, *b)?;
            let projected = multiply(u, multiply(adjoint(ctx, u)?, y)?)?;
            solve(u, projected)?
        }
        _ => return Err(invalid("decomposition", "expected a matrix decomposition")),
    };
    Ok(Value::Expr(with_guards(ctx, x, &guards)?))
}

fn call_matrix(ctx: &Ctx<'_>, name: &str, args: &[Expr]) -> Result<Expr, Error> {
    let op = ctx
        .operation(name)
        .ok_or_else(|| internal("missing matrix operation"))?;
    match ctx.call(
        op,
        &args.iter().map(|&e| Value::Expr(e)).collect::<Vec<_>>(),
    )? {
        Value::Expr(e) => Ok(e),
        _ => Err(internal("expected a matrix result")),
    }
}

fn roots(ctx: &Ctx<'_>, squared: &[Rational]) -> Result<Vec<Expr>, Error> {
    let half = ctx.rational(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)?;
    squared
        .iter()
        .map(|s| ctx.power(rational_expression(ctx, s)?, half))
        .collect()
}

fn scaled(ctx: &Ctx<'_>, a: &RationalMatrix, scale: &[Expr], columns: bool) -> Result<Expr, Error> {
    let mut entries = Vec::with_capacity(a.entries.len());
    for (i, value) in a.entries.iter().enumerate() {
        ctx.check()?;
        let k = if columns {
            i % a.columns
        } else {
            i / a.columns
        };
        entries.push(ctx.multiply(rational_expression(ctx, value)?, scale[k])?);
    }
    build(ctx, a.rows, a.columns, &entries)
}

fn qr(
    ctx: &Ctx<'_>,
    a: &RationalMatrix,
    full: bool,
    pivot: bool,
    guards: &[Expr],
) -> Result<Value, Error> {
    let qr = orthogonal::qr(a, full, pivot, ctx.run())?;
    let roots = roots(ctx, &qr.norms_squared)?;
    let inverse = roots
        .iter()
        .zip(&qr.norms_squared)
        .map(|(&root, s)| ctx.multiply(root, rational_expression(ctx, &s.reciprocal()?)?))
        .collect::<Result<Vec<_>, _>>()?;
    let q = scaled(ctx, &qr.basis, &inverse, true)?;
    let r = scaled(ctx, &qr.coefficients, &roots, false)?;
    if let Some(p) = qr.p {
        publish_factors(ctx, QRP, &[q, r, from_rational(ctx, &p)?], guards)
    } else {
        publish_factors(ctx, QR, &[q, r], guards)
    }
}

fn cholesky(
    ctx: &Ctx<'_>,
    a: RationalMatrix,
    pivot: bool,
    guards: &[Expr],
) -> Result<Value, Error> {
    let not_positive = || {
        Error::new(
            ErrorKind::Undefined { condition: None },
            "Cholesky requires a symmetric positive definite matrix",
        )
    };
    let ldl = triangular::ldl(a, pivot, ctx.run()).map_err(|e| {
        if matches!(e.kind, ErrorKind::Undefined { .. }) {
            not_positive()
        } else {
            e
        }
    })?;
    let squared: Vec<_> = (0..ldl.d.rows).map(|i| ldl.d.get(i, i).clone()).collect();
    if squared.iter().any(|d| d.signum() <= 0) {
        return Err(not_positive());
    }
    let l = scaled(ctx, &ldl.l, &roots(ctx, &squared)?, true)?;
    if let Some(p) = ldl.p {
        publish_factors(ctx, PCHOLESKY, &[from_rational(ctx, &p)?, l], guards)
    } else {
        publish_factors(ctx, CHOLESKY, &[l], guards)
    }
}

fn publish_integer<const N: usize>(
    ctx: &Ctx<'_>,
    head: &str,
    factors: [IntMatrix; N],
    guards: &[Expr],
) -> Result<Value, Error> {
    let mut matrices = Vec::with_capacity(N);
    for factor in factors {
        let entries = factor
            .entries
            .into_iter()
            .map(|n| ctx.integer(n))
            .collect::<Result<Vec<_>, _>>()?;
        matrices.push(build(ctx, factor.rows, factor.columns, &entries)?);
    }
    publish_factors(ctx, head, &matrices, guards)
}

fn defer_cases(ctx: &Ctx<'_>, args: &[Value], head: &str) -> Result<Value, Error> {
    let pending = super::parameter_cases::defer(ctx, "decomposition", args)?;
    super::parameter_cases::construct(ctx, head, &[pending]).map(Value::Expr)
}

fn unevaluated(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let operation = ctx
        .operation("decomposition")
        .ok_or_else(|| internal("missing matrix operation"))?;
    Ok(Value::Expr(ctx.unbounded_pending(
        verin_kernel::PendingSpec {
            operation,
            arguments: args.to_vec(),
            settings: ctx.settings().clone(),
            facts: verin_kernel::Facts::default(),
        },
        "an exact decomposition",
    )?))
}

fn adjoint(ctx: &Ctx<'_>, a: Expr) -> Result<Expr, Error> {
    let a = crate::matrix::read_dense(ctx, "decomposition.solve", a)?;
    let mut entries = Vec::with_capacity(a.entries.len());
    for j in 0..a.columns {
        for i in 0..a.rows {
            entries.push(call_matrix(
                ctx,
                "conjugate",
                &[a.entries[i * a.columns + j]],
            )?);
        }
    }
    build(ctx, a.columns, a.rows, &entries)
}

fn hessenberg(ctx: &Ctx<'_>, a: &RationalMatrix, guards: &[Expr]) -> Result<Value, Error> {
    let orthogonal::Qr {
        basis,
        norms_squared,
        coefficients,
        ..
    } = orthogonal::hessenberg(a, ctx.run())?;
    let lengths = roots(ctx, &norms_squared)?;
    let inverse = lengths
        .iter()
        .zip(&norms_squared)
        .map(|(&root, s)| ctx.multiply(root, rational_expression(ctx, &s.reciprocal()?)?))
        .collect::<Result<Vec<_>, _>>()?;
    let q = scaled(ctx, &basis, &inverse, true)?;
    let mut entries = Vec::with_capacity(a.entries.len());
    for (i, &length) in lengths.iter().enumerate() {
        ctx.check()?;
        for (j, &inverse_length) in inverse.iter().enumerate() {
            let entry = rational_expression(ctx, coefficients.get(i, j))?;
            entries.push(if i == j || coefficients.get(i, j).is_zero() {
                entry
            } else {
                ctx.multiply(entry, ctx.multiply(length, inverse_length)?)?
            });
        }
    }
    let h = build(ctx, a.rows, a.columns, &entries)?;
    publish_factors(ctx, HESSENBERG, &[q, h], guards)
}

fn svd(ctx: &Ctx<'_>, a: &RationalMatrix, full: bool, guards: &[Expr]) -> Result<Value, Error> {
    let Singular { values, u, v } = Singular::compute(ctx, a, full)?;
    let zero = ctx.integer(Integer::ZERO)?;
    let mut diagonal = vec![zero; u.len() * v.len()];
    for (i, value) in values.into_iter().enumerate() {
        diagonal[i * v.len() + i] = value;
    }
    let s = build(ctx, u.len(), v.len(), &diagonal)?;
    let u = singular::columns(ctx, a.rows, &u)?;
    let v = singular::columns(ctx, a.columns, &v)?;
    publish_factors(ctx, SVD, &[u, s, v], guards)
}

fn polar(ctx: &Ctx<'_>, a: &RationalMatrix, left: bool, guards: &[Expr]) -> Result<Value, Error> {
    let head = if left { LEFT_POLAR } else { POLAR };
    if singular::positive_definite(ctx, a)? {
        return publish(
            ctx,
            head,
            &[RationalMatrix::identity(a.rows), a.clone()],
            guards,
        );
    }
    let Singular { values, u, v } = Singular::from_gram(ctx, a, false)?;
    let zero = ctx.integer(Integer::ZERO)?;
    let rank = values.iter().take_while(|value| **value != zero).count();
    let axes = if left { &u } else { &v };
    let size = if left { a.rows } else { a.columns };
    let mut entries = vec![zero; a.rows * a.columns];
    for i in 0..a.rows {
        ctx.check()?;
        for j in 0..a.columns {
            let entry = &mut entries[i * a.columns + j];
            for k in 0..rank {
                *entry = ctx.add(*entry, ctx.multiply(u[k][i], v[k][j])?)?;
            }
        }
    }
    let u = build(ctx, a.rows, a.columns, &entries)?;
    let mut p = vec![zero; size * size];
    for i in 0..size {
        ctx.check()?;
        for j in 0..=i {
            let mut entry = zero;
            for (axis, &length) in axes.iter().zip(&values).take(rank) {
                entry = ctx.add(
                    entry,
                    ctx.multiply(length, ctx.multiply(axis[i], axis[j])?)?,
                )?;
            }
            p[i * size + j] = entry;
            p[j * size + i] = entry;
        }
    }
    let p = build(ctx, size, size, &p)?;
    publish_factors(ctx, head, &[u, p], guards)
}
