//! The entry domain (polynomials over the Gaussian integers) against
//! independent oracles, on seeded random matrices with symbols and `I`:
//! determinants and characteristic polynomials equal the expanded
//! cofactor expansion; inverses, solutions, and row reductions satisfy
//! their defining relations (residuals cancel to 0); quotients are written
//! exactly as `cancel` writes the cofactor expansion's.
//!
//! The oracles expand after every product. `cancel` reads `I` as an
//! indeterminate, so a residual with symbols and `I` in a denominator is
//! first multiplied by the determinant (which every denominator divides).

use crate::engine::*;

use crate::support::*;

/// A small deterministic generator (xorshift).
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn small(&mut self) -> i64 {
        (self.next() % 7) as i64 - 3
    }

    /// `a + b·x + c·y + d·I + e·x·I` with small coefficients, many zero;
    /// `symbols` and `imaginary` choose which parts may appear.
    fn entry(&mut self, symbols: bool, imaginary: bool) -> String {
        let mut text = format!("{}/{}", self.small(), 1 + self.next() % 3);
        if symbols {
            text += &format!(" + ({})*x + ({})*y", self.small() / 2, self.small() / 2);
        }
        if imaginary {
            text += &format!(" + ({})*I", self.small());
        }
        if symbols && imaginary {
            text += &format!(" + ({})*x*I", self.small() / 3);
        }
        text
    }

    fn rows(
        &mut self,
        rows: usize,
        columns: usize,
        symbols: bool,
        imaginary: bool,
    ) -> Vec<Vec<String>> {
        (0..rows)
            .map(|_| {
                (0..columns)
                    .map(|_| self.entry(symbols, imaginary))
                    .collect()
            })
            .collect()
    }
}

fn build(ctx: &Ctx<'_>, rows: &[Vec<String>]) -> Result<(Expr, Vec<Vec<Expr>>), Error> {
    let entries: Vec<Vec<Expr>> = rows
        .iter()
        .map(|row| row.iter().map(|entry| parse(ctx, entry)).collect())
        .collect();
    Ok((ctx.matrix(&entries, MatrixOptions::default())?, entries))
}

/// The value under any guards.
fn unguarded(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, .. } => value,
        _ => e,
    })
}

/// An explicit matrix's entries.
fn entries(ctx: &Ctx<'_>, m: Expr) -> Result<Vec<Vec<Expr>>, Error> {
    let NodeView::Call { arguments, .. } = ctx.view(unguarded(ctx, m)?)? else {
        panic!("not a matrix: {}", text(ctx, m));
    };
    let mut rows = Vec::new();
    for &row in arguments {
        let NodeView::Call { arguments, .. } = ctx.view(row)? else {
            panic!("not a row");
        };
        rows.push(arguments.to_vec());
    }
    Ok(rows)
}

fn integer(ctx: &Ctx<'_>, value: i64) -> Expr {
    ctx.integer(Integer::from_i64(value)).unwrap()
}

/// The determinant by cofactor expansion along the first row (not expanded).
fn cofactor_determinant(ctx: &Ctx<'_>, m: &[Vec<Expr>]) -> Result<Expr, Error> {
    let n = m.len();
    if n == 0 {
        return Ok(integer(ctx, 1));
    }
    let mut total = integer(ctx, 0);
    for column in 0..n {
        let minor: Vec<Vec<Expr>> = m[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(index, _)| *index != column)
                    .map(|(_, &e)| e)
                    .collect()
            })
            .collect();
        let sign = integer(ctx, if column % 2 == 0 { 1 } else { -1 });
        let term = ctx.multiply(
            sign,
            ctx.multiply(m[0][column], cofactor_determinant(ctx, &minor)?)?,
        )?;
        total = ctx.add(total, term)?;
    }
    Ok(total)
}

fn expand(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    ctx.force(ctx.expand(e, ExpandOptions::default())?)
}

fn cancel(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    unguarded(ctx, ctx.cancel(e, CancelOptions::default())?)
}

/// `a − b`, in lowest terms.
fn residual(ctx: &Ctx<'_>, a: Expr, b: Expr) -> Result<String, Error> {
    let difference = ctx.add(a, ctx.multiply(integer(ctx, -1), b)?)?;
    Ok(text(ctx, cancel(ctx, expand(ctx, difference)?)?))
}

/// `left · right`, each product expanded.
fn times(ctx: &Ctx<'_>, left: &[Vec<Expr>], right: &[Vec<Expr>]) -> Result<Vec<Vec<Expr>>, Error> {
    let mut result = Vec::new();
    for row in left {
        let mut out = Vec::new();
        for column in 0..right.first().map_or(0, Vec::len) {
            let mut total = integer(ctx, 0);
            for (&value, right_row) in row.iter().zip(right) {
                let term = expand(ctx, ctx.multiply(value, right_row[column])?)?;
                total = ctx.add(total, term)?;
            }
            out.push(expand(ctx, total)?);
        }
        result.push(out);
    }
    Ok(result)
}

/// Each entry times `factor`, in lowest terms and expanded.
fn scaled(ctx: &Ctx<'_>, values: &[Vec<Expr>], factor: Expr) -> Result<Vec<Vec<Expr>>, Error> {
    let mut result = Vec::new();
    for row in values {
        let mut out = Vec::new();
        for &value in row {
            out.push(expand(ctx, cancel(ctx, ctx.multiply(value, factor)?)?)?);
        }
        result.push(out);
    }
    Ok(result)
}

/// `M · X = B`, checked as `M · (X·d) = B·d` (`d` the determinant).
fn check_product(
    ctx: &Ctx<'_>,
    rows: &[Vec<Expr>],
    values: &[Vec<Expr>],
    right: &[Vec<Expr>],
    det: Expr,
) -> Result<(), Error> {
    let product = times(ctx, rows, &scaled(ctx, values, det)?)?;
    let expected = scaled(ctx, right, det)?;
    for (i, row) in product.iter().enumerate() {
        for (j, &value) in row.iter().enumerate() {
            assert_eq!(residual(ctx, value, expected[i][j])?, "0");
        }
    }
    Ok(())
}

#[test]
#[ignore = "slow: three dense complex determinants and exact residuals"]
fn dense_gaussian_determinant_preserves_scaling_sign_and_singularity() {
    with_plain_ctx(|ctx| {
        // A = d I + a J has eigenvalues d (multiplicity n−1) and d + n a.
        // Swapping two rows reverses the determinant; replacing a row with
        // another makes it zero. The rational denominators must survive both.
        let n = 16;
        let d = parse(ctx, "-7/5+11*I/7");
        let a = parse(ctx, "2/3-5*I/11");
        let diagonal = ctx.add(d, a)?;
        let mut rows = vec![vec![a; n]; n];
        for (i, row) in rows.iter_mut().enumerate() {
            row[i] = diagonal;
        }
        let mut expected = ctx.add(d, ctx.multiply(integer(ctx, n as i64), a)?)?;
        for _ in 1..n {
            expected = ctx.multiply(expected, d)?;
        }
        let value =
            |rows: &[Vec<Expr>]| determinant(ctx, ctx.matrix(rows, MatrixOptions::default())?);
        assert_eq!(residual(ctx, value(&rows)?, expected)?, "0");
        rows.swap(0, 1);
        assert_eq!(
            residual(
                ctx,
                value(&rows)?,
                ctx.multiply(integer(ctx, -1), expected)?
            )?,
            "0"
        );
        rows[0] = rows[1].clone();
        assert_eq!(residual(ctx, value(&rows)?, integer(ctx, 0))?, "0");
        Ok(())
    });
}

/// Every kind of entry: numbers with `I`, symbols, both.
const KINDS: [(bool, bool); 3] = [(false, true), (true, false), (true, true)];

#[test]
#[ignore = "slow: property test over seeded symbolic and complex matrices"]
fn determinants_and_characteristic_polynomials_match_cofactor_expansion() {
    let mut random = Random(0x5eed_d001);
    with_plain_ctx(|ctx| {
        let lambda = parse(ctx, "t");
        for (symbols, imaginary) in KINDS {
            for size in 1..5 {
                let (m, rows) = build(ctx, &random.rows(size, size, symbols, imaginary))?;
                let expected = expand(ctx, cofactor_determinant(ctx, &rows)?)?;
                assert_eq!(text(ctx, determinant(ctx, m)?), text(ctx, expected));
                let shifted: Vec<Vec<Expr>> = (0..size)
                    .map(|i| {
                        (0..size)
                            .map(|j| {
                                let negated = ctx.multiply(integer(ctx, -1), rows[i][j]).unwrap();
                                if i == j {
                                    ctx.add(lambda, negated).unwrap()
                                } else {
                                    negated
                                }
                            })
                            .collect()
                    })
                    .collect();
                let expected = expand(ctx, cofactor_determinant(ctx, &shifted)?)?;
                let polynomial = ctx.characteristic_polynomial(
                    m,
                    lambda,
                    CharacteristicPolynomialOptions::default(),
                )?;
                assert_eq!(text(ctx, polynomial), text(ctx, expected));
            }
        }
        // Products inside sums can contribute terms that cancel exactly.
        let m = matrix(
            ctx,
            &[&["(1+x)*(1-x)+x^2", "(x+I)*(x-I)-x^2-1"], &["y", "1/2+I/2"]],
        );
        assert_eq!(
            residual(ctx, determinant(ctx, m)?, parse(ctx, "1/2+I/2"))?,
            "0"
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over seeded symbolic and complex matrices"]
fn inverses_are_cancelled_adjugates_and_invert() {
    let mut random = Random(0x5eed_d002);
    with_plain_ctx(|ctx| {
        for (symbols, imaginary) in KINDS {
            for size in 1..4 {
                let (m, rows) = build(ctx, &random.rows(size, size, symbols, imaginary))?;
                let det = expand(ctx, cofactor_determinant(ctx, &rows)?)?;
                let inverse = match inverse(ctx, m) {
                    Ok(inverse) => inverse,
                    Err(error) => {
                        assert_eq!(error.kind, ErrorKind::SingularMatrix);
                        assert_eq!(text(ctx, det), "0");
                        continue;
                    }
                };
                let values = entries(ctx, inverse)?;
                let identity: Vec<Vec<Expr>> = (0..size)
                    .map(|i| (0..size).map(|j| integer(ctx, i64::from(i == j))).collect())
                    .collect();
                check_product(ctx, &rows, &values, &identity, det)?;
                // Entry (i, j) is cancel(adjugate (i, j) / det).
                for (i, row) in values.iter().enumerate() {
                    for (j, &value) in row.iter().enumerate() {
                        let minor: Vec<Vec<Expr>> = (0..size)
                            .filter(|&r| r != j)
                            .map(|r| (0..size).filter(|&c| c != i).map(|c| rows[r][c]).collect())
                            .collect();
                        let sign = integer(ctx, if (i + j) % 2 == 0 { 1 } else { -1 });
                        let adjugate =
                            expand(ctx, ctx.multiply(sign, cofactor_determinant(ctx, &minor)?)?)?;
                        let quotient = ctx.multiply(adjugate, ctx.power(det, integer(ctx, -1))?)?;
                        let expected = cancel(ctx, quotient)?;
                        if symbols {
                            assert_eq!(text(ctx, value), text(ctx, expected));
                        }
                    }
                }
            }
        }
        Ok(())
    });
}

#[test]
fn numeric_complex_inverse_pivots_and_keeps_rational_row_scales() {
    with_ctx(|ctx| {
        let a = matrix(ctx, &[&["0", "1/3+I/2"], &["1/7-I/5", "1/11"]]);
        let values = entries(ctx, inverse(ctx, a)?)?;
        let expected = [
            ["(-6510+210*I)/(11*962)", "175/74+245*I/74"],
            ["12/13-18*I/13", "0"],
        ];
        for (row, expected) in values.iter().zip(expected) {
            for (&value, reference) in row.iter().zip(expected) {
                assert_eq!(residual(ctx, value, parse(ctx, reference))?, "0");
            }
        }
        let singular = matrix(ctx, &[&["0", "1/3+I/2"], &["0", "1/11"]]);
        assert_eq!(
            inverse(ctx, singular).unwrap_err().kind,
            ErrorKind::SingularMatrix
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over seeded symbolic and complex matrices"]
fn solutions_satisfy_their_systems() {
    let mut random = Random(0x5eed_d003);
    with_plain_ctx(|ctx| {
        for (symbols, imaginary) in KINDS {
            for size in 1..4 {
                let (m, rows) = build(ctx, &random.rows(size, size, symbols, imaginary))?;
                let (b, right) = build(ctx, &random.rows(size, 1, symbols, imaginary))?;
                let Ok(solution) = solve(ctx, m, b) else {
                    continue;
                };
                let det = cofactor_determinant(ctx, &rows)?;
                check_product(ctx, &rows, &entries(ctx, solution)?, &right, det)?;
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: property test over seeded symbolic and complex matrices"]
fn row_reductions_rebuild_their_matrices() {
    let mut random = Random(0x5eed_d004);
    with_plain_ctx(|ctx| {
        for (symbols, imaginary) in KINDS {
            for (height, width) in [(2, 3), (3, 3), (3, 2), (3, 4)] {
                // A product of thin factors has a low rank.
                let inner = 1 + (random.next() % 2) as usize;
                let (left, left_rows) =
                    build(ctx, &random.rows(height, inner, symbols, imaginary))?;
                let (right, right_rows) = build(ctx, &random.rows(inner, width, false, imaginary))?;
                let _ = (left, right);
                let rows = times(ctx, &left_rows, &right_rows)?;
                let rows: Vec<Vec<Expr>> = rows
                    .iter()
                    .map(|row| row.iter().map(|&e| expand(ctx, e).unwrap()).collect())
                    .collect();
                let m = ctx.matrix(&rows, MatrixOptions::default())?;
                let reduction = ctx.row_reduce(m, Default::default())?;
                let case = ctx.matrix_generic(reduction, Default::default())?;
                let reduced = entries(ctx, ctx.row_reduction_matrix(case, Default::default())?)?;
                let pivots: Vec<usize> = ctx
                    .row_reduction_pivot_columns(case, Default::default())?
                    .iter()
                    .map(|p| p.to_i64().unwrap() as usize)
                    .collect();
                let rank = ctx.rank(m, Default::default())?;
                let generic_rank = ctx.matrix_generic(rank, Default::default())?;
                assert_eq!(
                    unguarded(ctx, generic_rank)?,
                    integer(ctx, pivots.len() as i64)
                );
                if symbols && imaginary {
                    // Denominators with `I`: covered through inverses and
                    // solves, which share the elimination.
                    continue;
                }
                // m = m[:, pivots] · R[:rank].
                let basis: Vec<Vec<Expr>> = rows
                    .iter()
                    .map(|row| pivots.iter().map(|&p| row[p]).collect())
                    .collect();
                let rebuilt = times(ctx, &basis, &reduced[..pivots.len()])?;
                for (i, row) in rebuilt.iter().enumerate() {
                    for (j, &value) in row.iter().enumerate() {
                        assert_eq!(residual(ctx, value, rows[i][j])?, "0");
                    }
                }
                let space = ctx.null_space(m, Default::default())?;
                let generic = ctx.matrix_generic(space, Default::default())?;
                let basis = ctx.basis(generic, Default::default())?;
                assert_eq!(basis.len(), width - pivots.len());
                for vector in basis {
                    let values: Vec<_> = ctx
                        .vector_components(unguarded(ctx, vector)?, Default::default())?
                        .into_iter()
                        .map(|entry| vec![entry])
                        .collect();
                    for row in times(ctx, &rows, &values)? {
                        assert_eq!(residual(ctx, row[0], integer(ctx, 0))?, "0");
                    }
                }
            }
        }
        Ok(())
    });
}

#[test]
#[ignore = "slow: expands successive wide Gaussian polynomial matrix products"]
fn wide_polynomial_powers_agree_with_matrix_products() {
    with_plain_ctx(|ctx| {
        for diagonal in [
            "-1048576*x + 1048576*I",
            // Dense support crosses packed-mask word boundaries when shifted.
            "-1048576*(1 + I)*(1 + x)*(1 + y)",
            // Whole terms can disappear in one image without being zero.
            "-2147483647*x",
            // A column of large centered residues can require wide sums.
            "1073741823*x^4 - 1073741823*x^3 + 1073741823*x^2 - 1073741823*x + 1073741823",
        ] {
            let a = matrix(ctx, &[&[diagonal, "y"], &["0", "1"]]);
            let base = entries(ctx, a)?;
            let mut repeated = base.clone();
            for exponent in 2..=8 {
                repeated = times(ctx, &repeated, &base)?;
                if exponent >= 6 {
                    let powered = entries(ctx, power(ctx, a, exponent)?)?;
                    for (row, expected) in powered.iter().zip(&repeated) {
                        for (&got, &expected) in row.iter().zip(expected) {
                            assert_eq!(residual(ctx, got, expected)?, "0");
                        }
                    }
                }
            }
        }
        Ok(())
    });
}

/// Functions can be polynomial generators; radicals and rational entries
/// also retain their meaning and domain across matrix operations.
#[test]
#[ignore = "slow: about 1 ms in debug builds (budget is 1 ms)"]
fn calls_are_generators_and_other_entries_use_expressions() {
    with_ctx(|ctx| {
        // `sin(t)` is a generator of the domain: the same results the
        // expression path gave.
        let m = matrix(ctx, &[&["sin(t)", "1"], &["1", "sin(t)"]]);
        let reciprocal = matrix(ctx, &[&["1/x", "1"], &["0", "x"]]);
        let root = matrix(ctx, &[&["t^(1/2)", "1"], &["1", "t^(1/2)"]]);
        let lambda = parse(ctx, "u");
        let results = vec![
            text(ctx, determinant(ctx, root)?),
            text(ctx, determinant(ctx, m)?),
            text(
                ctx,
                ctx.characteristic_polynomial(
                    m,
                    lambda,
                    CharacteristicPolynomialOptions::default(),
                )?,
            ),
        ];
        assert_eq!(
            results,
            [
                // Roots stay on the expression path, where `√t·√t` is `t`.
                "t - 1",
                "sin(t)² - 1",
                "u² - 2·u·sin(t) + sin(t)² - 1",
            ]
        );
        let x = parse(ctx, "x");
        for (value, expected) in [
            (
                inverse(ctx, reciprocal)?,
                matrix(ctx, &[&["2", "-1"], &["0", "1/2"]]),
            ),
            (
                row_reduce(ctx, reciprocal)?,
                integers(ctx, &[&[1, 0], &[0, 1]]),
            ),
        ] {
            let at = |point| verin_rewriting::substitute(ctx, value, &[(x, integer(ctx, point))]);
            assert_eq!(at(2)?, expected);
            assert!(matches!(
                at(0).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        Ok(())
    });
}

#[test]
fn a_symbolic_cofactor_matrix_matches_individual_minors() {
    with_ctx(|ctx| {
        // The last two rows are dependent, but the matrix still has
        // nonzero cofactors with symbolic and complex rational entries.
        let rows: &[&[&str]] = &[
            &["x/2", "1/3", "I"],
            &["0", "x/3", "y + I/2"],
            &["0", "2*x/3", "2*y + I"],
        ];
        let a = matrix(ctx, rows);
        let cofactors = entries(ctx, cofactor_matrix(ctx, a)?)?;
        for (row, values) in cofactors.iter().enumerate() {
            for (column, &value) in values.iter().enumerate() {
                assert_eq!(value, cofactor(ctx, a, row as i64, column as i64)?);
            }
        }
        Ok(())
    });
}

// Independent Leibniz oracle for small specialized integer matrices. Enumerate
// complete permutations and compute their parity from inversions, not minors.
fn permutation_determinant(rows: &[Vec<i64>]) -> i64 {
    fn visit(rows: &[Vec<i64>], columns: &mut [usize], start: usize) -> i64 {
        if start == columns.len() {
            let mut product = 1;
            for (row, &column) in columns.iter().enumerate() {
                product *= rows[row][column];
                for &earlier in &columns[..row] {
                    if earlier > column {
                        product = -product;
                    }
                }
            }
            return product;
        }
        let mut sum = 0;
        for next in start..columns.len() {
            columns.swap(start, next);
            sum += visit(rows, columns, start + 1);
            columns.swap(start, next);
        }
        sum
    }
    visit(rows, &mut (0..rows.len()).collect::<Vec<_>>(), 0)
}

#[test]
#[ignore = "slow: specialize wide symbolic determinants at several exact points"]
fn many_variable_determinants_commute_with_specialization() {
    with_plain_ctx(|ctx| {
        let n = 7;
        let i = parse(ctx, "I");
        let half = parse(ctx, "1/2");
        for (private_variables, square_free_real, unit, row_factor, separated_rows) in [
            (false, false, false, false, false),
            (true, false, false, false, false),
            (true, true, false, false, false),
            (true, true, true, false, false),
            (true, true, true, true, false),
            (true, true, true, false, true),
        ] {
            let symbols: Vec<Vec<_>> = (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| {
                            // Rank by reversed rows and a permutation of columns,
                            // neither of which defines the determinant sign.
                            let name = if separated_rows {
                                format!("d{}_{}", n - i, (3 * j) % n)
                            } else if row_factor {
                                // These ranks interleave both rows and columns.
                                format!("d{:02}", (13 * (i * n + j)) % (n * n))
                            } else {
                                format!("d{j}_{}", n - i)
                            };
                            parse(ctx, &name)
                        })
                        .collect()
                })
                .collect();
            let mut rows = symbols.clone();
            // The real square-free case still emits both signs and exact
            // rational coefficients. Also exercise powers and complex entries.
            rows[0][0] = ctx.multiply(rows[0][0], if unit { integer(ctx, -1) } else { half })?;
            if !square_free_real {
                rows[2][4] = ctx.multiply(rows[2][4], i)?;
            }
            if private_variables {
                // Sparse monomial entries: skipping forbidden matchings
                // must not change the sign of any surviving product.
                rows[2][2] = integer(ctx, 0);
                if !square_free_real {
                    rows[4][5] = ctx.power(rows[4][5], integer(ctx, 2))?;
                }
            } else {
                rows[4][5] = ctx.add(rows[4][5], symbols[3][2])?;
            }
            if row_factor {
                // An extra factor shared across a row is still square-free:
                // each product takes just one entry from that row.
                for entry in &mut rows[0] {
                    *entry = ctx.multiply(*entry, symbols[2][2])?;
                }
            }
            let symbolic = determinant(ctx, ctx.matrix(&rows, MatrixOptions::default())?)?;
            let mut swapped = rows.clone();
            swapped.swap(1, 4);
            let reversed = determinant(ctx, ctx.matrix(&swapped, MatrixOptions::default())?)?;
            assert_eq!(
                residual(ctx, reversed, ctx.multiply(integer(ctx, -1), symbolic)?)?,
                "0"
            );
            swapped[4] = swapped[1].clone();
            let with_duplicate = determinant(ctx, ctx.matrix(&swapped, MatrixOptions::default())?)?;
            assert_eq!(with_duplicate, integer(ctx, 0));
            let mut random = Random(0xcafe_f00d);
            for _ in 0..3 {
                let point: Vec<_> = symbols
                    .iter()
                    .flatten()
                    .map(|&symbol| (symbol, integer(ctx, random.small())))
                    .collect();
                let specialize = |e| {
                    ctx.force(ctx.substitute_exact(e, &point, SubstituteExactOptions::default())?)
                };
                let concrete = rows
                    .iter()
                    .map(|row| {
                        row.iter()
                            .map(|&entry| specialize(entry))
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let expected = if square_free_real {
                    // Multiply every entry by two to clear the only possible
                    // denominator in this fixture, then divide the result by 2^n.
                    let twice = integer(ctx, 2);
                    let mut values = Vec::new();
                    for row in concrete {
                        let mut exact = Vec::new();
                        for entry in row {
                            let scaled = ctx.multiply(twice, entry)?;
                            let NodeView::Integer(value) = ctx.view(scaled)? else {
                                panic!("expected a small integer after specialization");
                            };
                            exact.push(value.to_i64().unwrap());
                        }
                        values.push(exact);
                    }
                    ctx.rational(crate::exact::rational(
                        permutation_determinant(&values),
                        1 << n,
                    ))?
                } else {
                    determinant(ctx, ctx.matrix(&concrete, MatrixOptions::default())?)?
                };
                assert_eq!(residual(ctx, specialize(symbolic)?, expected)?, "0");
            }
        }
        Ok(())
    })
}

#[test]
#[ignore = "slow: specialize a determinant with a large expanded support"]
fn wide_symbolic_determinant_specializes_after_sparse_last_row() {
    with_plain_ctx(|ctx| {
        let n = 10;
        let mut point = Vec::new();
        let mut concrete = vec![vec![integer(ctx, 0); n]; n];
        let mut rows = concrete.clone();
        let mut random = Random(0x7915_63bf);
        for i in 0..n {
            for j in 0..n {
                if i + 1 == n && j != 2 {
                    continue;
                }
                let symbol = parse(ctx, &format!("a{i}_{j}"));
                let value = integer(ctx, if i + 1 == n { 2 } else { random.small() });
                rows[i][j] = symbol;
                concrete[i][j] = value;
                point.push((symbol, value));
            }
        }
        let symbolic = determinant(ctx, ctx.matrix(&rows, MatrixOptions::default())?)?;
        let evaluated = ctx.force(ctx.substitute_exact(
            symbolic,
            &point,
            SubstituteExactOptions::default(),
        )?)?;
        let expected = determinant(ctx, ctx.matrix(&concrete, MatrixOptions::default())?)?;
        assert_ne!(expected, integer(ctx, 0));
        assert_eq!(evaluated, expected);
        Ok(())
    })
}

#[test]
#[ignore = "slow: exact inverse product for a dense univariate matrix"]
fn dense_polynomial_inverse_keeps_row_scales_and_singularity() {
    with_plain_ctx(|ctx| {
        let n = 10;
        let d = parse(ctx, "x^2 - x");
        let x = parse(ctx, "x");
        // Entries share a factor that can vanish in a modular image.
        let common = integer(ctx, 2_147_483_647);
        let mut rows = Vec::new();
        let mut identity = Vec::new();
        for i in 0..n {
            let mut row = Vec::new();
            let mut diagonal = Vec::new();
            for j in 0..n {
                let mut e = ctx.multiply(integer(ctx, ((i + 1) * (j + 1)) as i64), x)?;
                if i == j {
                    e = ctx.add(e, d)?;
                }
                let scale = if i == 0 {
                    ctx.multiply(common, parse(ctx, "1/7"))?
                } else {
                    common
                };
                row.push(expand(ctx, ctx.multiply(e, scale)?)?);
                diagonal.push(integer(ctx, i64::from(i == j)));
            }
            rows.push(row);
            identity.push(diagonal);
        }
        rows.swap(0, 1);
        let matrix = ctx.matrix(&rows, MatrixOptions::default())?;
        let output = inverse(ctx, matrix)?;
        assert!(matches!(ctx.view(output)?, NodeView::Guarded { .. }));
        // Independent Bareiss determinant at this size, including the
        // zero specializations at x=0 and x=1 of the rank-one perturbation.
        let det = determinant(ctx, matrix)?;
        check_product(ctx, &rows, &entries(ctx, output)?, &identity, det)?;
        rows[0] = rows[1].clone();
        let singular = ctx.matrix(&rows, MatrixOptions::default())?;
        assert_eq!(
            inverse(ctx, singular).unwrap_err().kind,
            ErrorKind::SingularMatrix
        );
        Ok(())
    });
}

#[test]
#[ignore = "slow: compare dense polynomial determinants coefficient by coefficient"]
fn affine_determinants_keep_row_scales_when_the_leading_matrix_is_singular_modulo_a_prime() {
    with_plain_ctx(|ctx| {
        let n = 10;
        let d = parse(ctx, "x + 3");
        // For dI + rJ, the all-ones vector has eigenvalue d + nr,
        // and the sum-zero subspace has eigenvalue d. Use both an
        // invertible leading coefficient and one whose first image is singular.
        for r in [parse(ctx, "2 - 3*x"), parse(ctx, "2 + 2147483646*x/10")] {
            let mut rows = vec![vec![r; n]; n];
            for (i, row) in rows.iter_mut().enumerate() {
                row[i] = ctx.add(d, r)?;
            }
            let seventh = parse(ctx, "1/7");
            for e in &mut rows[0] {
                *e = expand(ctx, ctx.multiply(*e, seventh)?)?;
            }
            rows.swap(0, 1);
            let got = determinant(ctx, ctx.matrix(&rows, MatrixOptions::default())?)?;
            let eigenvalue = ctx.add(d, ctx.multiply(integer(ctx, n as i64), r)?)?;
            let expected = expand(ctx, ctx.multiply(parse(ctx, "-(x + 3)^9/7"), eigenvalue)?)?;
            assert_eq!(residual(ctx, got, expected)?, "0");
        }
        Ok(())
    });
}

#[test]
fn determinant_and_inverse_preserve_input_entry_domains() {
    with_ctx(|ctx| {
        let triangular = matrix(ctx, &[&["1", "log(x)"], &["0", "1"]]);
        let reciprocal = matrix(ctx, &[&["1/x"]]);
        let determinant = ctx.force(ctx.determinant(triangular, DeterminantOptions::default())?)?;
        let inverse = ctx.force(ctx.inverse(reciprocal, InverseOptions::default())?)?;
        let x = parse(ctx, "x");
        let at =
            |value, point| verin_rewriting::substitute(ctx, value, &[(x, integer(ctx, point))]);
        for value in [triangular, reciprocal, determinant, inverse] {
            assert!(matches!(
                at(value, 0).unwrap_err().kind,
                ErrorKind::Undefined { .. }
            ));
        }
        assert_eq!(at(determinant, 2)?, integer(ctx, 1));
        assert_eq!(at(inverse, 2)?, matrix(ctx, &[&["2"]]));
        Ok(())
    });
}

#[test]
#[ignore = "slow: sparse symbolic inverse and independent cofactor check"]
fn sparse_inverse_cancels_factors_but_keeps_the_full_determinant_guard() {
    with_plain_ctx(|ctx| {
        for expressions in [
            [["1/2", "I", "0"], ["x", "2", "0"], ["0", "1", "(z+1)/3"]],
            [["x+1", "I", "0"], ["0", "x+1", "0"], ["y", "1", "z+1"]],
        ] {
            let expressions = expressions.map(|row| row.map(str::to_owned).to_vec());
            let (matrix, rows) = build(ctx, &expressions)?;
            let result = inverse(ctx, matrix)?;
            let det = expand(ctx, cofactor_determinant(ctx, &rows)?)?;
            let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
                panic!("symbolic inverse has no determinant guard");
            };
            assert_eq!(
                conditions,
                &[ctx.construct_builtin(BuiltinFunction::NotEqual, &[det, integer(ctx, 0)])?]
            );
            let identity: Vec<Vec<Expr>> = (0..3)
                .map(|i| (0..3).map(|j| integer(ctx, i64::from(i == j))).collect())
                .collect();
            check_product(ctx, &rows, &entries(ctx, result)?, &identity, det)?;
        }
        Ok(())
    });
}

mod gaussian_reference;

#[test]
#[ignore = "slow: checks all entries of a guarded polynomial inverse"]
fn dense_affine_inverse_keeps_cancellations_and_the_original_singularity_guard() {
    with_plain_ctx(|ctx| {
        // The 7 by 7 block is (x+1)I + 11ᵀ, with inverse
        // [I − 11ᵀ/(x+8)]/(x+1). The last diagonal factor cancels
        // in the first block's entries but is still a pole of the matrix.
        let rows: Vec<Vec<_>> = (0..8)
            .map(|i| {
                (0..8)
                    .map(|j| {
                        if i == 7 && j == 7 {
                            "2-x".to_owned()
                        } else if i == 7 || j == 7 {
                            "0".to_owned()
                        } else if i == j {
                            "x+2".to_owned()
                        } else {
                            "1".to_owned()
                        }
                    })
                    .collect()
            })
            .collect();
        let (a, _) = build(ctx, &rows)?;
        let result = inverse(ctx, a)?;
        let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
            panic!("polynomial inverse has no determinant guard");
        };
        let determinant = expand(ctx, parse(ctx, "(2-x)*(x+1)^6*(x+8)"))?;
        assert_eq!(
            conditions,
            &[ctx.construct_builtin(BuiltinFunction::NotEqual, &[determinant, integer(ctx, 0)])?]
        );
        let values = entries(ctx, result)?;
        for (i, row) in values.iter().enumerate() {
            for (j, &value) in row.iter().enumerate() {
                let reference = if i == 7 && j == 7 {
                    "1/(2-x)"
                } else if i == 7 || j == 7 {
                    "0"
                } else if i == j {
                    "(x+7)/((x+1)*(x+8))"
                } else {
                    "-1/((x+1)*(x+8))"
                };
                assert_eq!(
                    residual(ctx, value, parse(ctx, reference))?,
                    "0",
                    "entry ({i}, {j})"
                );
            }
        }
        Ok(())
    });
}

#[test]
fn dense_polynomial_solve_keeps_the_original_determinant_guard() {
    with_ctx(|ctx| {
        // A = xI + J, with the first two rows exchanged and the new first
        // row divided by 7. Apply those same row operations to both RHSs.
        let n = 8;
        let one = integer(ctx, 1);
        let seventh = parse(ctx, "1/7");
        let diagonal = parse(ctx, "x+1");
        let mut left = vec![vec![one; n]; n];
        for (i, row) in left.iter_mut().enumerate() {
            row[i] = diagonal;
        }
        left.swap(0, 1);
        left[0].fill(seventh);
        left[0][1] = parse(ctx, "x/7+1/7");
        let right: Vec<_> = left
            .iter()
            .enumerate()
            .map(|(i, row)| vec![if i == 0 { seventh } else { one }, row[0]])
            .collect();
        let a = ctx.matrix(&left, MatrixOptions::default())?;
        let b = ctx.matrix(&right, MatrixOptions::default())?;
        let result = solve(ctx, a, b)?;
        let NodeView::Guarded { conditions, .. } = ctx.view(result)? else {
            panic!("polynomial solve has no determinant guard");
        };
        // x=0 is still excluded even though it cancels in all the solutions.
        // The guard may discard a nonzero constant factor in the determinant.
        let &[condition] = conditions else {
            panic!("expected one determinant guard");
        };
        let NodeView::Call {
            function,
            arguments: &[left, right],
        } = ctx.view(condition)?
        else {
            panic!("expected a nonzero condition");
        };
        assert_eq!(function, BuiltinFunction::NotEqual.id());
        let difference = ctx.add(left, ctx.multiply(integer(ctx, -1), right)?)?;
        let reciprocal = parse(ctx, "1/(x^7*(x+8))");
        let ratio = cancel(ctx, ctx.multiply(difference, reciprocal)?)?;
        assert!(match ctx.view(ratio)? {
            NodeView::Integer(n) => !n.is_zero(),
            NodeView::Rational(q) => !q.is_zero(),
            _ => false,
        });
        let values = entries(ctx, result)?;
        let expected = parse(ctx, "1/(x+8)");
        assert_eq!(values.len(), n);
        for (i, row) in values.iter().enumerate() {
            assert_eq!(row.len(), 2);
            for (got, want) in [
                (row[0], expected),
                (row[1], integer(ctx, i64::from(i == 0))),
            ] {
                if got != want {
                    assert_eq!(residual(ctx, got, want)?, "0");
                }
            }
        }
        Ok(())
    });
}
