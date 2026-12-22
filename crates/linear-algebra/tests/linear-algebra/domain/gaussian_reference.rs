//! A test-only Gaussian-rational oracle. It divides each pivot row in the
//! field immediately, unlike the production fraction-free integer path.

use crate::engine::*;
use crate::support::*;

#[derive(Clone)]
struct Number(Rational, Rational);

impl Number {
    const ZERO: Self = Self(Rational::ZERO, Rational::ZERO);
    const ONE: Self = Self(Rational::ONE, Rational::ZERO);

    fn small(re: i64, im: i64, d: i64) -> Self {
        let part = |n| crate::exact::rational(n, d);
        Self(part(re), part(im))
    }

    fn is_zero(&self) -> bool {
        self.0.is_zero() && self.1.is_zero()
    }

    fn negate(&self) -> Self {
        Self(self.0.negate(), self.1.negate())
    }

    fn subtract(&self, rhs: &Self, run: &Run) -> Self {
        Self(
            self.0.subtract(&rhs.0, run).unwrap(),
            self.1.subtract(&rhs.1, run).unwrap(),
        )
    }

    fn multiply(&self, rhs: &Self, run: &Run) -> Self {
        let mul = |a: &Rational, b| a.multiply(b, run).unwrap();
        Self(
            mul(&self.0, &rhs.0)
                .subtract(&mul(&self.1, &rhs.1), run)
                .unwrap(),
            mul(&self.0, &rhs.1)
                .add(&mul(&self.1, &rhs.0), run)
                .unwrap(),
        )
    }

    fn reciprocal(&self, run: &Run) -> Self {
        let a2 = self.0.multiply(&self.0, run).unwrap();
        let b2 = self.1.multiply(&self.1, run).unwrap();
        let norm = a2.add(&b2, run).unwrap();
        Self(
            self.0.divide(&norm, run).unwrap(),
            self.1.negate().divide(&norm, run).unwrap(),
        )
    }

    fn expression(&self, ctx: &Ctx<'_>, i: Expr) -> Expr {
        let re = ctx.rational(self.0.clone()).unwrap();
        let im = ctx.rational(self.1.clone()).unwrap();
        ctx.add(re, ctx.multiply(im, i).unwrap()).unwrap()
    }
}

fn matrix_expr(ctx: &Ctx<'_>, i: Expr, columns: usize, rows: &[Vec<Number>]) -> Expr {
    if rows.is_empty() || columns == 0 {
        return ctx
            .zero_matrix(
                &Integer::from_u64(rows.len() as u64),
                &Integer::from_u64(columns as u64),
                ZeroMatrixOptions::default(),
            )
            .unwrap();
    }
    let rows: Vec<Vec<_>> = rows
        .iter()
        .map(|row| row.iter().map(|a| a.expression(ctx, i)).collect())
        .collect();
    ctx.matrix(&rows, MatrixOptions::default()).unwrap()
}

fn reduce(rows: &mut [Vec<Number>], columns: usize, run: &Run) -> (Vec<usize>, Number) {
    let mut pivots = Vec::new();
    let mut det = Number::ONE;
    for col in 0..columns {
        let next = pivots.len();
        // Pick the last nonzero row to exercise a different pivot policy.
        let Some(found) = (next..rows.len()).rev().find(|&r| !rows[r][col].is_zero()) else {
            continue;
        };
        if next != found {
            rows.swap(next, found);
            det = det.negate();
        }
        let pivot = &rows[next][col];
        det = det.multiply(pivot, run);
        let scale = pivot.reciprocal(run);
        for entry in &mut rows[next] {
            *entry = entry.multiply(&scale, run);
        }
        let normalized = rows[next].clone();
        for (r, row) in rows.iter_mut().enumerate() {
            if r == next || row[col].is_zero() {
                continue;
            }
            let factor = row[col].clone();
            for (entry, v) in row.iter_mut().zip(&normalized) {
                *entry = entry.subtract(&v.multiply(&factor, run), run);
            }
        }
        pivots.push(col);
    }
    if pivots.len() != columns {
        det = Number::ZERO;
    }
    (pivots, det)
}

fn check_reduction(ctx: &Ctx<'_>, i: Expr, cols: usize, rows: &[Vec<Number>]) -> Result<(), Error> {
    let a = matrix_expr(ctx, i, cols, rows);
    let mut oracle = rows.to_vec();
    let (pivots, det) = reduce(&mut oracle, cols, ctx.run());
    assert_eq!(
        ctx.force(row_reduce(ctx, a)?)?,
        matrix_expr(ctx, i, cols, &oracle)
    );
    assert_eq!(rank(ctx, a)? as usize, pivots.len());
    let null = null_space(ctx, a)?;
    assert_eq!(null.len(), cols - pivots.len());
    // Check the residuals against the original rows, independently of the
    // matrix-vector multiply path and of the spelling of complex coefficients.
    let zero = ctx.integer(Integer::ZERO)?;
    for v in null {
        let components = ctx.vector_components(v, Default::default())?;
        assert_eq!(components.len(), cols);
        for row in rows {
            let mut residual = zero;
            for (entry, &component) in row.iter().zip(&components) {
                if !entry.is_zero() {
                    residual =
                        ctx.add(residual, ctx.multiply(entry.expression(ctx, i), component)?)?;
                }
            }
            if residual != zero {
                assert_eq!(super::expand(ctx, residual)?, zero);
            }
        }
    }
    if rows.len() == cols {
        assert_eq!(determinant(ctx, a)?, det.expression(ctx, i));
    }
    Ok(())
}

#[test]
fn empty_and_scalar_matrices_match_plain_elimination() {
    with_ctx(|ctx| {
        let i = parse(ctx, "I");
        let empty = matrix_expr(ctx, i, 0, &[]);
        check_reduction(ctx, i, 0, &[])?;
        assert_eq!(inverse(ctx, empty)?, empty);
        assert_eq!(ctx.force(solve(ctx, empty, empty)?)?, empty);
        check_reduction(ctx, i, 0, &[vec![], vec![]])?;
        check_reduction(ctx, i, 2, &[vec![Number::ZERO; 2], vec![Number::ZERO; 2]])?;
        for entry in [
            Number::ZERO,
            Number::small(0, -2, 3),
            Number::small(-3, 2, 5),
        ] {
            let rows = [vec![entry.clone()]];
            check_reduction(ctx, i, 1, &rows)?;
            let a = matrix_expr(ctx, i, 1, &rows);
            if entry.is_zero() {
                assert!(inverse(ctx, a).is_err());
                let b = matrix_expr(ctx, i, 1, &[vec![Number::small(0, 1, 3)]]);
                assert!(matches!(
                    solve(ctx, a, b).and_then(|e| ctx.force(e)),
                    Err(Error {
                        kind: ErrorKind::Undefined { .. },
                        ..
                    })
                ));
            } else {
                let expected = [vec![entry.reciprocal(ctx.run())]];
                assert_eq!(inverse(ctx, a)?, matrix_expr(ctx, i, 1, &expected));
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: exact reduction and expanded null residuals near the 1 ms budget"]
fn complex_rank_deficiency_matches_plain_elimination() {
    with_ctx(|ctx| {
        let i = parse(ctx, "I");
        let a = vec![
            Number::ZERO,
            Number::small(0, 1, 3),
            Number::small(-2, 1, 5),
            Number::ONE,
        ];
        let b = vec![
            Number::ZERO,
            Number::ZERO,
            Number::small(0, 2, 7),
            Number::small(-3, 0, 2),
        ];
        let c = a
            .iter()
            .zip(&b)
            .map(|(x, y)| x.subtract(y, ctx.run()))
            .collect();
        check_reduction(ctx, i, 4, &[b, c, a])
    });
}

#[test]
#[ignore = "slow: many Gaussian-rational matrices against plain elimination"]
fn complex_solves_and_reductions_match_plain_elimination() {
    with_ctx(|ctx| {
        let i = parse(ctx, "I");
        let mut rng = super::Random(0x5ed4_9811);
        for n in [2, 3, 4] {
            for wide in [false, true] {
                for _ in 0..5 {
                    let mut next = || {
                        let mut z =
                            Number::small(rng.small(), rng.small(), 1 + (rng.next() % 7) as i64);
                        if wide {
                            let scale = Rational::from_integer(Integer::ONE.shift_left(140));
                            z.0 = z.0.multiply(&scale, ctx.run()).unwrap();
                            z.1 = z.1.divide(&scale, ctx.run()).unwrap();
                        }
                        z
                    };
                    let rows: Vec<Vec<_>> =
                        (0..n).map(|_| (0..n).map(|_| next()).collect()).collect();
                    check_reduction(ctx, i, n, &rows)?;
                    let a = matrix_expr(ctx, i, n, &rows);
                    for width in [1, n + 1] {
                        let right: Vec<Vec<_>> = (0..n)
                            .map(|_| (0..width).map(|_| next()).collect())
                            .collect();
                        let b = matrix_expr(ctx, i, width, &right);
                        let mut augmented: Vec<Vec<_>> = rows
                            .iter()
                            .zip(&right)
                            .map(|(a, b)| a.iter().chain(b).cloned().collect())
                            .collect();
                        if reduce(&mut augmented, n, ctx.run()).0.len() == n {
                            let expected: Vec<_> =
                                augmented.into_iter().map(|row| row[n..].to_vec()).collect();
                            assert_eq!(
                                ctx.force(solve(ctx, a, b)?)?,
                                matrix_expr(ctx, i, width, &expected)
                            );
                        }
                    }
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: compare large rational reductions against plain elimination"]
fn wide_rational_reduction_matches_plain_elimination_after_unlucky_images() {
    with_ctx(|ctx| {
        let i = parse(ctx, "I");
        let run = ctx.run();
        let n = 20;
        let width = n + 8;
        let scale = Rational::from_integer(Integer::from_i64(-((1 << 33) + 1)));
        let bad = Integer::from_u64(9_223_372_036_854_775_783)
            .multiply(&Integer::from_u64((1 << 61) - 1), run)?;
        // Preserve the first pivot, hide it but leave a later pivot in
        // its row, or hide the entire first equation in the bad images.
        for (hide_pivot, hide_row) in [(false, false), (true, false), (true, true)] {
            let mut rows = vec![vec![Number::ZERO; width]; n + 2];
            rows[0][0] = if hide_pivot {
                Number(Rational::from_integer(bad.clone()), Rational::ZERO)
            } else {
                Number::ONE
            };
            if !hide_row {
                for free in 0..8 {
                    rows[0][n + free] = Number::small(free as i64 - 3, 0, 1);
                }
            }
            for (j, row) in rows.iter_mut().take(n).enumerate().skip(1) {
                row[j] = Number::ONE;
                row[j - 1] = Number(scale.clone(), Rational::ZERO);
            }
            rows[n] = rows[0]
                .iter()
                .zip(&rows[n - 1])
                .map(|(a, b)| a.subtract(b, run))
                .collect();
            rows[n + 1] = rows[n - 2]
                .iter()
                .zip(&rows[1])
                .map(|(a, b)| b.subtract(a, run))
                .collect();
            rows.reverse();
            check_reduction(ctx, i, width, &rows)?;
        }
        Ok(())
    });
}
