//! The operations on the entry domain, for matrices that are not
//! numbers-only but whose entries the domain reads. Each returns `None`
//! when the matrix is not in the domain, so the caller takes the
//! expression path.
//!
//! Results are written back once: polynomials expanded, numbers in
//! `ℚ(ⅈ)` as `a + b·ⅈ`, and other quotients in lowest terms exactly as
//! `cancel` writes them (see `lowest_terms`).

use verin_kernel::{Ctx, Error, ErrorKind, Expr, Integer, NodeView, Rational};

use super::elimination::{Elimination, Numbers, eliminate, is_constant_multiple};
use super::gaussian::Prepared;
use super::lowest_terms::Ring;
use super::polynomial::{Polynomial, not_exact};
use super::{Domain, Gaussian, Reach, berkowitz, read_matrix};
use crate::matrix::Dense;
use crate::operations::{determinant::normalize_zero, inverse::determinant_is_zero};
use crate::symbolic::elimination::SymbolicReduction;
use crate::symbolic::{mentions, nonzero_condition};

fn product(ctx: &Ctx<'_>, values: &[Integer]) -> Result<Integer, Error> {
    let mut total = Integer::ONE;
    for value in values {
        total = total.multiply(value, ctx.run())?;
    }
    Ok(total)
}

/// The determinant of a square matrix, expanded.
pub(crate) fn determinant(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Expr>, Error> {
    let n = dense.rows;
    let Some(read) = super::read_entries(ctx, &dense.entries)? else {
        return Ok(None);
    };
    // Only opaque generators can contribute relations beyond polynomial
    // arithmetic. Keep the ordinary rational, Gaussian and symbol paths cheap.
    let mut opaque = false;
    for &variable in &read.reader.variables {
        opaque |= !matches!(ctx.view(variable)?, NodeView::Symbol(_));
    }
    let normalize = |value| {
        if opaque {
            normalize_zero(ctx, value)
        } else {
            Ok(value)
        }
    };
    let Some(layout) = read.packed_layout(n, n, Reach::Minors) else {
        return super::determinant::wide(ctx, read, n)?
            .map(normalize)
            .transpose();
    };
    // Leave small or sparse Gaussian matrices to fraction-free elimination.
    let gaussian = n >= 16 && read.reader.variables.is_empty() && read.reader.imaginary.is_some();
    let degree = (n >= 10
        && read.reader.variables.len() == 1
        && read.reader.imaginary.is_none()
        && read.terms.iter().filter(|terms| !terms.is_empty()).count() >= dense.entries.len() / 2
        && read.terms.iter().all(|terms| super::degree(terms, 0) <= 1))
    .then(|| super::minor_degree(&read.terms, n, n, 0))
    .and_then(|degree| usize::try_from(degree).ok())
    .filter(|degree| (8..=super::interpolate_determinant::MAX_DEGREE).contains(degree));
    let read = read.pack(n, n, layout);
    if read.domain.variables.is_empty() {
        let (domain, entries, multipliers) = read.constant_rows(ctx)?;
        let write =
            |value| number_expression(ctx, &domain, value, &wide_product(ctx, &multipliers)?);
        if gaussian && entries.iter().filter(|entry| !entry.is_zero()).count() >= entries.len() / 2
        {
            let coefficients: Vec<_> = entries
                .iter()
                .map(|z| (z.re.to_integer(), z.im.to_integer()))
                .collect();
            if let Some((re, im)) =
                crate::exact::multimodular::gaussian::determinant(n, &coefficients, ctx.run())?
            {
                let value = Gaussian {
                    re: super::Wide::from_integer(&re),
                    im: super::Wide::from_integer(&im),
                };
                return write(value).map(Some);
            }
        }
        let elimination = eliminate(&mut Numbers::new(ctx.run()), n, n, entries, n, false)?;
        return Ok(Some(match elimination.determinant() {
            Some(value) => write(value)?,
            None => ctx.integer(Integer::ZERO)?,
        }));
    }
    let (mut domain, entries, multipliers) = read.by_rows(ctx)?;
    if let Some(degree) = degree
        && let Some(polynomial) =
            super::interpolate_determinant::Evaluation::new(n, &entries, ctx.run())?
                .determinant(degree, ctx.run())?
    {
        let value = domain.expression(ctx, &polynomial, &product(ctx, &multipliers)?)?;
        return normalize(value).map(Some);
    }
    let elimination = eliminate(&mut domain.arithmetic, n, n, entries, n, false)?;
    normalize(determinant_expression(
        ctx,
        &domain,
        &elimination,
        &multipliers,
    )?)
    .map(Some)
}

/// `±D_n / Π multipliers`, or 0 if the elimination found fewer than `n`
/// pivots.
fn determinant_expression(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    elimination: &Elimination,
    multipliers: &[Integer],
) -> Result<Expr, Error> {
    match elimination.determinant() {
        Some(value) => domain.expression(ctx, &value, &product(ctx, multipliers)?),
        None => ctx.integer(Integer::ZERO),
    }
}

/// `value / scale`, written as the polynomial path writes a constant.
fn number_expression(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    value: Gaussian,
    scale: &Integer,
) -> Result<Expr, Error> {
    domain.expression(ctx, &Polynomial::constant(value), scale)
}

fn wide_product(ctx: &Ctx<'_>, values: &[super::Wide]) -> Result<Integer, Error> {
    let mut total = super::Wide::ONE;
    for value in values {
        total = total.multiply(value, ctx.run())?;
    }
    Ok(total.to_integer())
}

/// The expanded characteristic polynomial in `variable`, or `None` when
/// `variable` is not a symbol apart from the entries'.
pub(crate) fn characteristic_polynomial(
    ctx: &Ctx<'_>,
    dense: &Dense,
    variable: Expr,
) -> Result<Option<Expr>, Error> {
    if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) {
        return Ok(None);
    }
    let Some(read) = read_matrix(
        ctx,
        dense.rows,
        dense.columns,
        &dense.entries,
        Reach::Products,
    )?
    else {
        return Ok(None);
    };
    // The variable must be apart from every symbol and generator (a
    // generator such as `sin(x)` is a constant to the domain).
    for &known in &read.domain.variables {
        if mentions(ctx, known, variable)? {
            return Ok(None);
        }
    }
    // M = N / d, so det(x·I − M) has coefficients c_k(N) / d^k.
    let n = dense.rows;
    let (domain, coefficients, denominator) = if read.domain.variables.is_empty() {
        let (domain, entries, denominator) = read.constant_whole(ctx)?;
        let coefficients =
            berkowitz::characteristic_coefficients(&mut Numbers::new(ctx.run()), n, &entries)?;
        let coefficients = coefficients.into_iter().map(Polynomial::constant).collect();
        (domain, coefficients, denominator)
    } else {
        let (mut domain, entries, denominator) = read.whole(ctx)?;
        let coefficients =
            berkowitz::characteristic_coefficients(&mut domain.arithmetic, n, &entries)?;
        (domain, coefficients, denominator)
    };
    let mut parts = Vec::new();
    let mut scale = Integer::ONE;
    for (index, coefficient) in coefficients.iter().enumerate() {
        let power = n - index;
        let extra = match power {
            0 => None,
            1 => Some(variable),
            _ => Some(ctx.power(variable, ctx.integer(Integer::from_i64(power as i64))?)?),
        };
        domain.push_terms(ctx, coefficient, &scale, extra, &mut parts)?;
        scale = scale.multiply(&denominator, ctx.run())?;
    }
    Ok(Some(match parts.as_slice() {
        [] => ctx.integer(Integer::ZERO)?,
        [only] => *only,
        _ => ctx.construct_builtin(verin_kernel::BuiltinFunction::Add, &parts)?,
    }))
}

/// `numerator / denominator` in lowest terms: a number `a + b·ⅈ` when it is
/// one, else `cancel` of the quotient.
fn quotient(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    numerator: &Polynomial,
    denominator: &Polynomial,
    ring: &mut Option<Ring>,
) -> Result<Expr, Error> {
    if numerator.is_zero() {
        return ctx.integer(Integer::ZERO);
    }
    if let (Some(top), Some(bottom)) = (numerator.constant_value(), denominator.constant_value()) {
        return number_quotient(ctx, domain, &top, &bottom);
    }
    // A constant quotient has the denominator's monomials: test that
    // before dividing.
    if is_constant_multiple(&mut domain.arithmetic, numerator, denominator)?
        && let Some(exact) = domain.arithmetic.divide_exact(numerator, denominator)?
        && let Some(value) = exact.constant_value()
    {
        return number_quotient(ctx, domain, &value, &Gaussian::ONE);
    }
    domain.lowest_terms(ctx, ring, numerator, denominator)
}

/// Prepare the common divisor of a batch of exact complex coefficients.
struct NumberDivisor {
    conjugate: Option<Gaussian>,
    denominator: Integer,
}

impl NumberDivisor {
    fn new(ctx: &Ctx<'_>, bottom: &Gaussian) -> Result<Self, Error> {
        let (conjugate, denominator) = if bottom.is_real() {
            (None, bottom.re.to_integer())
        } else {
            (
                Some(bottom.conjugate()),
                bottom.norm(ctx.run())?.to_integer(),
            )
        };
        Ok(Self {
            conjugate,
            denominator,
        })
    }

    /// `top / bottom`, 0 included.
    fn write(&self, ctx: &Ctx<'_>, domain: &Domain<'_>, top: &Gaussian) -> Result<Expr, Error> {
        if top.is_zero() {
            ctx.integer(Integer::ZERO)
        } else {
            self.quotient(ctx, domain, top)
        }
    }

    fn quotient(&self, ctx: &Ctx<'_>, domain: &Domain<'_>, top: &Gaussian) -> Result<Expr, Error> {
        let run = ctx.run();
        let product;
        let numerator = if let Some(conjugate) = &self.conjugate {
            product = top.multiply(conjugate, run)?;
            &product
        } else {
            top
        };
        let normalized = |part: &super::wide::Wide| {
            if part.is_zero() {
                Ok(Rational::ZERO)
            } else {
                Rational::new(part.to_integer(), self.denominator.clone(), run)
            }
        };
        domain.number(ctx, normalized(&numerator.re)?, normalized(&numerator.im)?)
    }
}

/// `top / bottom` for Gaussian integers, `bottom` nonzero.
fn number_quotient(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    top: &Gaussian,
    bottom: &Gaussian,
) -> Result<Expr, Error> {
    let run = ctx.run();
    let numerator = top.multiply(&bottom.conjugate(), run)?;
    let norm = bottom.norm(run)?.to_integer();
    let re = Rational::new(numerator.re.to_integer(), norm.clone(), run)?;
    let im = Rational::new(numerator.im.to_integer(), norm, run)?;
    domain.number(ctx, re, im)
}

/// Row reduction over rational functions in the entries' symbols (or over
/// `ℚ(ⅈ)`), guarded by its symbolic pivots, as `symbolic::elimination`.
pub(crate) fn row_reduce(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<SymbolicReduction>, Error> {
    let Some(read) = read_matrix(
        ctx,
        dense.rows,
        dense.columns,
        &dense.entries,
        Reach::Minors,
    )?
    else {
        return Ok(None);
    };
    let (rows, columns) = (dense.rows, dense.columns);
    if read.domain.variables.is_empty() {
        let (domain, entries, _) = read.constant_rows(ctx)?;
        return row_reduce_numbers(ctx, &domain, rows, columns, entries).map(Some);
    }
    let (mut domain, entries, multipliers) = read.by_rows(ctx)?;
    if dense.is_square() && rows > 0 {
        // A square matrix whose determinant is not identically zero reduces
        // to the identity exactly where the determinant is nonzero.
        let bareiss = eliminate(
            &mut domain.arithmetic,
            rows,
            rows,
            entries.clone(),
            rows,
            false,
        )?;
        if bareiss.pivots.len() == rows {
            let determinant = determinant_expression(ctx, &domain, &bareiss, &multipliers)?;
            if determinant_is_zero(ctx, determinant)? {
                // The generator ring may hide relations between entries.
                return Ok(None);
            }
            let guards = nonzero_condition(ctx, determinant)?.into_iter().collect();
            return identity_reduction(ctx, rows, guards).map(Some);
        }
    }
    let elimination = eliminate(
        &mut domain.arithmetic,
        rows,
        columns,
        entries,
        columns,
        true,
    )?;
    let Some(guards) = pivot_guards(ctx, &mut domain, &elimination)? else {
        return Ok(None);
    };
    let last = elimination.last_pivot();
    let mut ring = None;
    reduction(ctx, &elimination, guards, |entry| {
        quotient(ctx, &mut domain, entry, &last, &mut ring)
    })
    .map(Some)
}

/// The numbers-only domain, where every pivot is known exactly.
pub(crate) fn gaussian_row_reduce(
    ctx: &Ctx<'_>,
    dense: &Dense,
) -> Result<Option<SymbolicReduction>, Error> {
    let Some(read) = read_matrix(
        ctx,
        dense.rows,
        dense.columns,
        &dense.entries,
        Reach::Minors,
    )?
    else {
        return Ok(None);
    };
    if !read.domain.variables.is_empty() {
        return Ok(None);
    }
    let (domain, entries, _) = read.constant_rows(ctx)?;
    row_reduce_numbers(ctx, &domain, dense.rows, dense.columns, entries).map(Some)
}

/// [`row_reduce`] over the Gaussian integers, for matrices of numbers:
/// exact pivots need no guards.
fn row_reduce_numbers(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    rows: usize,
    columns: usize,
    entries: Vec<Gaussian>,
) -> Result<SymbolicReduction, Error> {
    if rows == 1 && columns == 1 {
        // The Gaussian reader has already tested the scalar exactly;
        // neither a pivot search nor fraction-free elimination is needed.
        if !entries[0].is_zero() {
            return identity_reduction(ctx, 1, Vec::new());
        }
        return Ok(SymbolicReduction {
            rows,
            columns,
            reduced: vec![ctx.integer(Integer::ZERO)?],
            pivots: Vec::new(),
            guards: Vec::new(),
        });
    }
    let mut numbers = Numbers::new(ctx.run());
    if rows == columns && rows > 0 {
        let bareiss = eliminate(&mut numbers, rows, rows, entries.clone(), rows, false)?;
        if bareiss.pivots.len() == rows {
            return identity_reduction(ctx, rows, Vec::new());
        }
    }
    let elimination = eliminate(&mut numbers, rows, columns, entries, columns, true)?;
    let divisor = NumberDivisor::new(ctx, &elimination.last_pivot())?;
    reduction(ctx, &elimination, Vec::new(), |entry| {
        divisor.write(ctx, domain, entry)
    })
}

fn identity_reduction(
    ctx: &Ctx<'_>,
    rows: usize,
    guards: Vec<Expr>,
) -> Result<SymbolicReduction, Error> {
    let (zero, one) = (ctx.integer(Integer::ZERO)?, ctx.integer(Integer::ONE)?);
    let mut reduced = vec![zero; rows * rows];
    for index in 0..rows {
        reduced[index * rows + index] = one;
    }
    Ok(SymbolicReduction {
        rows,
        columns: rows,
        reduced,
        pivots: (0..rows).collect(),
        guards,
    })
}

/// The reduced row echelon form from a Gauss–Jordan elimination, each
/// entry outside the pivot columns divided by the last pivot by `divide`.
fn reduction<V: super::elimination::Value>(
    ctx: &Ctx<'_>,
    elimination: &Elimination<V>,
    guards: Vec<Expr>,
    mut divide: impl FnMut(&V) -> Result<Expr, Error>,
) -> Result<SymbolicReduction, Error> {
    let (rows, columns) = (elimination.rows, elimination.columns);
    let zero = ctx.integer(Integer::ZERO)?;
    let one = ctx.integer(Integer::ONE)?;
    let mut is_pivot = vec![false; columns];
    for &pivot in &elimination.pivots {
        is_pivot[pivot] = true;
    }
    let mut reduced = vec![zero; rows * columns];
    for (row, &pivot) in elimination.pivots.iter().enumerate() {
        for column in 0..columns {
            reduced[row * columns + column] = if column == pivot {
                one
            } else if is_pivot[column] {
                zero
            } else {
                divide(elimination.at(row, column))?
            };
        }
    }
    Ok(SymbolicReduction {
        rows,
        columns,
        reduced,
        pivots: elimination.pivots.clone(),
        guards,
    })
}

/// `value ≠ 0` for each pivot's Gauss-Jordan value `D_k / D_(k−1)` that
/// is not a number, as the expression path names them.
fn pivot_guards(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    elimination: &Elimination,
) -> Result<Option<Vec<Expr>>, Error> {
    let mut guards = Vec::new();
    if domain.variables.is_empty() {
        return Ok(Some(guards));
    }
    let mut previous = Polynomial::one();
    let mut ring = None;
    for pivot in &elimination.pivot_values {
        if !is_constant_multiple(&mut domain.arithmetic, pivot, &previous)? {
            let value = domain.lowest_terms(ctx, &mut ring, pivot, &previous)?;
            if determinant_is_zero(ctx, value)? {
                return Ok(None);
            }
            guards.extend(nonzero_condition(ctx, value)?);
        }
        previous = pivot.clone();
    }
    Ok(Some(guards))
}

fn singular() -> Error {
    Error::new(
        ErrorKind::SingularMatrix,
        "the matrix is singular (its determinant is 0), so it has no inverse; linear_solve and null_space handle singular systems",
    )
}

/// Entries (row-major) and the guards they need.
pub(crate) type Guarded = (Vec<Expr>, Vec<Expr>);

/// What a square solve in the domain found.
pub(crate) enum Square {
    /// Some entry is outside the domain.
    Outside,
    Singular,
    Solved(Guarded),
}

/// `M⁻¹ · B` for a square `M` (`n × n`) and `B` (`n × width`, row-major),
/// with the guard `det M ≠ 0`.
pub(crate) fn solve_square(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &[Expr],
    width: usize,
) -> Result<Square, Error> {
    solve_square_with(ctx, matrix, right, width, true)
}

/// A cleared system already has explicit guards for its original poles.
/// Avoid up to n² multivariate GCDs merely to change the presentation of
/// a guarded answer; the small univariate path still reduces fractions.
pub(crate) fn solve_cleared(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &[Expr],
    width: usize,
) -> Result<Square, Error> {
    solve_square_with(ctx, matrix, right, width, false)
}

fn solve_square_with(
    ctx: &Ctx<'_>,
    matrix: &Dense,
    right: &[Expr],
    width: usize,
    lowest_terms: bool,
) -> Result<Square, Error> {
    let n = matrix.rows;
    let total = n + width;
    let mut joined = Vec::with_capacity(n * total);
    for row in 0..n {
        joined.extend((0..n).map(|column| matrix.entry(row, column)));
        joined.extend_from_slice(&right[row * width..(row + 1) * width]);
    }
    let Some(read) = read_matrix(ctx, n, total, &joined, Reach::Minors)? else {
        return Ok(Square::Outside);
    };
    if read.domain.variables.is_empty() {
        let (domain, entries, _) = read.constant_rows(ctx)?;
        return solve_numbers(ctx, &domain, n, width, entries);
    }
    let degree = (lowest_terms
        && n >= 8
        && width != 0
        && read.domain.variables.len() == 1
        && read.domain.imaginary.is_none()
        && read
            .terms
            .chunks_exact(total)
            .flat_map(|row| &row[..n])
            .filter(|term| !term.is_empty())
            .count()
            >= n * n / 2)
        .then(|| super::minor_degree(&read.terms, n, total, 0))
        .and_then(|degree| usize::try_from(degree).ok())
        .filter(|degree| (8..=super::interpolate_determinant::MAX_DEGREE).contains(degree));
    let form = SolveForm {
        cleared: !lowest_terms,
        reduce_entries: lowest_terms
            || (n <= 4
                && width <= 4
                && read.domain.variables.len() == 1
                && read.domain.imaginary.is_none()
                && super::minor_degree(&read.terms, n, total, 0) <= 64),
    };
    let (mut domain, entries, multipliers) = read.by_rows(ctx)?;
    if let Some(degree) = degree
        && let Some((numerators, denominator)) =
            super::interpolate_solve::solve(n, width, degree, &entries, ctx.run())?
    {
        return write_interpolated_solve(ctx, &mut domain, &numerators, &denominator, &multipliers);
    }
    if !lowest_terms && (3..=6).contains(&n) && domain.variables.len() >= 2 {
        return solve_cleared_by_cofactors(ctx, n, width, &mut domain, &entries);
    }
    solve_packed(ctx, n, width, domain, entries, &multipliers, form)
}

/// On small multivariate systems, reuse the same cofactors for the
/// determinant and every column of adj(A) B. This trades the tiny subset
/// table for avoiding divisions by intermediate multivariate minors.
fn solve_cleared_by_cofactors(
    ctx: &Ctx<'_>,
    n: usize,
    width: usize,
    domain: &mut Domain<'_>,
    entries: &[Polynomial],
) -> Result<Square, Error> {
    let stride = n + width;
    let (subsets, minors) = super::adjugate::cofactor_minors(domain, n, entries, stride)?;
    let minor = |i: usize, j: usize| &minors[i * subsets + ((subsets - 1) ^ (1 << j))];
    let denominator = domain
        .arithmetic
        .signed_dot((0..n).map(|i| (minor(i, 0), &entries[i * stride], i % 2 != 0)))?;
    let determinant = domain.expression(ctx, &denominator, &Integer::ONE)?;
    if determinant_is_zero(ctx, determinant)? {
        return Ok(Square::Singular);
    }
    let reciprocal = ctx.power(determinant, ctx.integer(Integer::from_i64(-1))?)?;
    let mut solution = Vec::with_capacity(n * width);
    for j in 0..n {
        for column in 0..width {
            ctx.check()?;
            let top = domain.arithmetic.signed_dot((0..n).map(|i| {
                (
                    minor(i, j),
                    &entries[i * stride + n + column],
                    (i + j) % 2 != 0,
                )
            }))?;
            solution.push(ctx.multiply(domain.expression(ctx, &top, &Integer::ONE)?, reciprocal)?);
        }
    }
    let guards = solve_guards(ctx, determinant, false)?;
    Ok(Square::Solved((solution, guards)))
}

fn write_interpolated_solve(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    numerators: &[Polynomial],
    denominator: &Polynomial,
    multipliers: &[Integer],
) -> Result<Square, Error> {
    // The same row scales applied to A and B; the rational solution
    // stays unchanged. Undo the scales only for the original determinant.
    let determinant = domain.expression(ctx, denominator, &product(ctx, multipliers)?)?;
    if determinant_is_zero(ctx, determinant)? {
        return Ok(Square::Singular);
    }
    let mut shared = super::lowest_terms::UnivariateQuotient::new(ctx, domain, denominator)?;
    let mut ring = None;
    let mut solution = Vec::with_capacity(numerators.len());
    for entry in numerators {
        let fast = match shared.as_mut() {
            Some(shared) => shared.write(ctx, domain, entry)?,
            None => None,
        };
        solution.push(match fast {
            Some(value) => value,
            None => quotient(ctx, domain, entry, denominator, &mut ring)?,
        });
    }
    let guards = nonzero_condition(ctx, determinant)?.into_iter().collect();
    Ok(Square::Solved((solution, guards)))
}

struct SolveForm {
    cleared: bool,
    reduce_entries: bool,
}

fn solve_packed(
    ctx: &Ctx<'_>,
    n: usize,
    width: usize,
    mut domain: Domain<'_>,
    entries: Vec<Polynomial>,
    multipliers: &[Integer],
    form: SolveForm,
) -> Result<Square, Error> {
    let total = n + width;
    // For a small sparse polynomial system with one right-hand side,
    // share the column-subset minors rather than multiplying pairs of
    // minors and dividing the resulting expanded polynomials again.
    if width == 1 && (2..=4).contains(&n) && domain.arithmetic.uses_sparse_accumulator() {
        let (denominator, numerators) = shared_solve_minors(&mut domain, n, &entries)?;
        if denominator.is_zero() {
            return Ok(Square::Singular);
        }
        let determinant = domain.expression(ctx, &denominator, &product(ctx, multipliers)?)?;
        if determinant_is_zero(ctx, determinant)? {
            return Ok(Square::Singular);
        }
        let mut ring = None;
        let reciprocal = common_reciprocal(ctx, &domain, &denominator, form.reduce_entries)?;
        let solution = numerators
            .iter()
            .map(|entry| {
                if let Some(reciprocal) = reciprocal {
                    ctx.multiply(domain.expression(ctx, entry, &Integer::ONE)?, reciprocal)
                } else {
                    quotient(ctx, &mut domain, entry, &denominator, &mut ring)
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        let guards = solve_guards(ctx, determinant, !form.cleared)?;
        return Ok(Square::Solved((solution, guards)));
    }
    // For narrow right-hand sides, do not reduce every earlier row on
    // the way down: compute the corresponding adjugate products on the
    // way back up instead.
    let triangular = width < n;
    let elimination = eliminate(&mut domain.arithmetic, n, total, entries, n, !triangular)?;
    if elimination.pivots.len() < n {
        return Ok(Square::Singular);
    }
    let determinant = determinant_expression(ctx, &domain, &elimination, multipliers)?;
    if determinant_is_zero(ctx, determinant)? {
        return Ok(Square::Singular);
    }
    let last = elimination.last_pivot();
    let numerators = if triangular {
        let mut numerators = vec![Polynomial::zero(); n * width];
        for row in (0..n).rev() {
            ctx.check()?;
            for column in 0..width {
                let rhs = elimination.at(row, n + column);
                // For U X = B, compute N = D X. Its entries are minors
                // by Cramer's rule, so each U[i,i] divides the residual.
                numerators[row * width + column] = if row == n - 1 {
                    rhs.clone()
                } else {
                    let products = ((row + 1)..n)
                        .map(|j| (elimination.at(row, j), &numerators[j * width + column]));
                    domain
                        .arithmetic
                        .back_substitute([&last, rhs], products, elimination.at(row, row))?
                        .ok_or_else(not_exact)?
                };
            }
        }
        Some(numerators)
    } else {
        // The left block is D·I, so the solution is the right block over D.
        None
    };
    let mut ring = None;
    let mut solution = Vec::with_capacity(n * width);
    let reciprocal = common_reciprocal(ctx, &domain, &last, form.reduce_entries)?;
    for row in 0..n {
        for column in 0..width {
            let entry = match &numerators {
                Some(entries) => &entries[row * width + column],
                None => elimination.at(row, n + column),
            };
            solution.push(if let Some(reciprocal) = reciprocal {
                ctx.multiply(domain.expression(ctx, entry, &Integer::ONE)?, reciprocal)?
            } else {
                quotient(ctx, &mut domain, entry, &last, &mut ring)?
            });
        }
    }
    let guards = solve_guards(ctx, determinant, !form.cleared)?;
    Ok(Square::Solved((solution, guards)))
}

fn common_reciprocal(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    denominator: &Polynomial,
    lowest_terms: bool,
) -> Result<Option<Expr>, Error> {
    if lowest_terms {
        Ok(None)
    } else {
        let denominator = domain.expression(ctx, denominator, &Integer::ONE)?;
        Ok(Some(
            ctx.power(denominator, ctx.integer(Integer::from_i64(-1))?)?,
        ))
    }
}

fn solve_guards(ctx: &Ctx<'_>, determinant: Expr, lowest_terms: bool) -> Result<Vec<Expr>, Error> {
    if lowest_terms {
        return Ok(nonzero_condition(ctx, determinant)?.into_iter().collect());
    }
    if ctx
        .facts(determinant)?
        .bits
        .contains(verin_kernel::FactBits::NONZERO)
    {
        return Ok(Vec::new());
    }
    // A cleared determinant can have opaque generators but no symbols.
    // In that case the absence of symbols is not proof of nonzeroness.
    let zero = ctx.integer(Integer::ZERO)?;
    Ok(vec![ctx.construct_builtin(
        verin_kernel::BuiltinFunction::NotEqual,
        &[determinant, zero],
    )?])
}

/// `M⁻¹ · B` for `[M | B]` (`n × (n + width)`, row denominators cleared)
/// over the Gaussian integers: the same steps as [`solve_packed`] with no
/// sparse terms or monomial arithmetic. Exact pivoting decides
/// singularity, and numbers need no guards.
fn solve_numbers(
    ctx: &Ctx<'_>,
    domain: &Domain<'_>,
    n: usize,
    width: usize,
    entries: Vec<Gaussian>,
) -> Result<Square, Error> {
    let run = ctx.run();
    let total = n + width;
    let triangular = width < n;
    let elimination = eliminate(&mut Numbers::new(run), n, total, entries, n, !triangular)?;
    if elimination.pivots.len() < n {
        return Ok(Square::Singular);
    }
    let last = elimination.last_pivot();
    let numerators = if triangular {
        // As in `solve_packed`: N = D X, and each U[i,i] divides exactly.
        let mut numerators = vec![Gaussian::ZERO; n * width];
        for row in (0..n).rev() {
            run.check()?;
            let divisor = Prepared::new(elimination.at(row, row), run)?;
            for column in 0..width {
                let rhs = elimination.at(row, n + column);
                numerators[row * width + column] = if row == n - 1 {
                    rhs.clone()
                } else {
                    let mut sum = last.multiply(rhs, run)?;
                    for j in (row + 1)..n {
                        let (left, right) =
                            (elimination.at(row, j), &numerators[j * width + column]);
                        if !left.is_zero() && !right.is_zero() {
                            sum = sum.subtract(&left.multiply(right, run)?);
                        }
                    }
                    divisor.divide_exact(sum, run)?.ok_or_else(not_exact)?
                };
            }
        }
        Some(numerators)
    } else {
        None
    };
    let divisor = NumberDivisor::new(ctx, &last)?;
    let mut solution = Vec::with_capacity(n * width);
    for row in 0..n {
        run.check()?;
        for column in 0..width {
            let entry = match &numerators {
                Some(entries) => &entries[row * width + column],
                None => elimination.at(row, n + column),
            };
            solution.push(divisor.write(ctx, domain, entry)?);
        }
    }
    Ok(Square::Solved((solution, Vec::new())))
}

/// The `n`-row minors of `[M | b]`, by Laplace expansion on the last
/// row. Each column subset needs only one minor of the first `k` rows,
/// shared by every containing subset of size `k + 1`.
fn shared_solve_minors(
    domain: &mut Domain<'_>,
    n: usize,
    entries: &[Polynomial],
) -> Result<(Polynomial, Vec<Polynomial>), Error> {
    let columns = n + 1;
    let len = 1usize << columns;
    let mut minors = vec![Polynomial::zero(); len];
    for (column, entry) in entries[..columns].iter().enumerate() {
        minors[1 << column] = entry.clone();
    }
    for count in 2..=n {
        domain.arithmetic.run.check()?;
        let row = &entries[(count - 1) * columns..count * columns];
        for subset in 1..len {
            if subset.count_ones() as usize != count {
                continue;
            }
            let mut remaining = subset;
            let mut subtract = count.is_multiple_of(2);
            let summands = std::iter::from_fn(|| {
                if remaining == 0 {
                    return None;
                }
                let column = remaining.trailing_zeros() as usize;
                let bit = 1 << column;
                remaining ^= bit;
                let negate = subtract;
                subtract = !subtract;
                Some((&minors[subset ^ bit], &row[column], negate))
            });
            minors[subset] = domain.arithmetic.signed_dot(summands)?;
        }
    }
    let all = len - 1;
    let determinant = std::mem::take(&mut minors[all ^ (1 << n)]);
    let numerators = (0..n)
        .map(|column| {
            let minor = std::mem::take(&mut minors[all ^ (1 << column)]);
            if (n - 1 - column).is_multiple_of(2) {
                minor
            } else {
                minor.negate()
            }
        })
        .collect();
    Ok((determinant, numerators))
}

/// The inverse of a square matrix and its guard, or `None` outside the
/// domain; a singular matrix raises `SingularMatrix`.
pub(crate) fn inverse(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Guarded>, Error> {
    let n = dense.rows;
    let Some(read) = super::read_entries(ctx, &dense.entries)? else {
        return inverse_of_fractions(ctx, dense);
    };
    // For small sparse matrices the shared cofactors beat even scalar
    // elimination. Clearing denominators preserves every zero entry.
    let small_sparse = (3..=4).contains(&n)
        && read
            .terms
            .iter()
            .filter(|entry| entry.is_empty())
            .take(n)
            .count()
            == n;
    let degree = if n >= 8
        && read.reader.variables.len() == 1
        && read.reader.imaginary.is_none()
        && read.terms.iter().filter(|terms| !terms.is_empty()).count() >= dense.entries.len() / 2
    {
        super::minor_degree(&read.terms, n, n, 0)
    } else {
        0
    };
    let Some(layout) = read.packed_layout(n, n, Reach::Minors) else {
        return Ok(None);
    };
    let read = read.pack(n, n, layout);
    if read.domain.variables.is_empty() && !small_sparse {
        let (domain, entries, multipliers) = read.constant_rows(ctx)?;
        let mut joined = Vec::with_capacity(2 * entries.len());
        let mut entries = entries.into_iter();
        for (i, scale) in multipliers.into_iter().enumerate() {
            joined.extend(entries.by_ref().take(n));
            let start = joined.len();
            joined.resize(start + n, Gaussian::ZERO);
            joined[start + i].re = scale;
        }
        // The reader accepted only exact numbers, sums, products and
        // natural powers. There are no implicit generator domains.
        return match solve_numbers(ctx, &domain, n, n, joined)? {
            Square::Solved(result) => Ok(Some(result)),
            _ => Err(singular()),
        };
    }
    let (mut domain, entries, multipliers) = read.by_rows(ctx)?;
    let result = if (5..=super::interpolate_determinant::MAX_DEGREE as u64).contains(&degree)
        && let Some(result) =
            univariate_inverse(ctx, &mut domain, n, degree as usize, &entries, &multipliers)?
    {
        result
    } else if small_sparse {
        sparse_inverse(ctx, &mut domain, n, &entries, &multipliers)?
    } else {
        // The right-hand side is the identity, scaled by the same row
        // denominators as the left. Its constants do not enlarge the layout.
        let mut joined = Vec::with_capacity(2 * entries.len());
        let mut entries = entries.into_iter();
        for (i, scale) in multipliers.iter().enumerate() {
            joined.extend(entries.by_ref().take(n));
            let start = joined.len();
            joined.resize_with(start + n, Polynomial::zero);
            joined[start + i].terms.push((
                0,
                Gaussian {
                    re: super::Wide::from_integer(scale),
                    im: super::Wide::ZERO,
                },
            ));
        }
        solve_packed(
            ctx,
            n,
            n,
            domain,
            joined,
            &multipliers,
            SolveForm {
                cleared: false,
                reduce_entries: true,
            },
        )?
    };
    match result {
        Square::Outside => Ok(None),
        Square::Singular => Err(singular()),
        Square::Solved((entries, mut guards)) => {
            guards.extend(verin_core_functions::generator_guards(
                ctx,
                &dense.entries,
                &entries,
            )?);
            Ok(Some((entries, guards)))
        }
    }
}

/// The polynomial reader rejects negative powers. Clear the entries of
/// `[A | I]` together, so that the augmented right side is the diagonal
/// matrix of row multipliers, not another identity matrix.
fn inverse_of_fractions(ctx: &Ctx<'_>, dense: &Dense) -> Result<Option<Guarded>, Error> {
    crate::operations::inverse::with_symbolic_budget(ctx, |ctx| {
        let n = dense.rows;
        let zero = ctx.integer(Integer::ZERO)?;
        let one = ctx.integer(Integer::ONE)?;
        let mut right = Dense {
            rows: n,
            columns: n,
            entries: vec![zero; dense.entries.len()],
        };
        for i in 0..n {
            right.entries[i * n + i] = one;
        }
        let Some((left, right, mut guards)) = super::clear_rows::clear(ctx, dense, &right)? else {
            return Ok(None);
        };
        match solve_cleared(ctx, &left, &right.entries, n)? {
            Square::Solved((entries, more)) => {
                guards.extend(more);
                Ok(Some((entries, guards)))
            }
            Square::Singular => Err(singular()),
            Square::Outside => Ok(None),
        }
    })
}

/// Share the cofactors of a small sparse matrix. Unlike Gauss–Jordan,
/// no intermediate polynomial products have to be divided back out.
fn sparse_inverse(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    n: usize,
    entries: &[Polynomial],
    multipliers: &[Integer],
) -> Result<Square, Error> {
    let (subsets, minors) = super::adjugate::cofactor_minors(domain, n, entries, n)?;
    let all = subsets - 1;
    let denominator = domain
        .arithmetic
        .signed_dot((0..n).map(|j| (&entries[j], &minors[all ^ (1 << j)], j % 2 != 0)))?;
    if denominator.is_zero() {
        return Ok(Square::Singular);
    }
    let guards = if domain.variables.is_empty() {
        Vec::new()
    } else {
        let determinant = domain.expression(ctx, &denominator, &product(ctx, multipliers)?)?;
        if determinant_is_zero(ctx, determinant)? {
            return Ok(Square::Singular);
        }
        nonzero_condition(ctx, determinant)?.into_iter().collect()
    };
    let numeric = denominator
        .constant_value()
        .filter(|_| domain.variables.is_empty());
    let conjugate = numeric.as_ref().map(Gaussian::conjugate);
    let norm = numeric.as_ref().map(|d| d.norm(ctx.run())).transpose()?;
    let mut ring = domain.inverse_ring(ctx, entries, &denominator, n)?;
    let multipliers: Vec<_> = multipliers.iter().map(super::Wide::from_integer).collect();
    let mut solution = Vec::with_capacity(n * n);
    for row in 0..n {
        for (col, scale) in multipliers.iter().enumerate() {
            let mut entry = minors[col * subsets + (all ^ (1 << row))].clone();
            if !scale.is_one() {
                for (_, coefficient) in &mut entry.terms {
                    *coefficient = coefficient.scale(scale, ctx.run())?;
                }
            }
            if (row + col) % 2 != 0 {
                entry = entry.negate();
            }
            if let (Some(conjugate), Some(norm)) = (&conjugate, &norm) {
                if let Some(value) = entry.constant_value() {
                    let value = value.multiply(conjugate, ctx.run())?;
                    solution.push(domain.number(
                        ctx,
                        ratio(ctx, &value.re, norm)?,
                        ratio(ctx, &value.im, norm)?,
                    )?);
                } else {
                    solution.push(ctx.integer(Integer::ZERO)?);
                }
            } else {
                solution.push(quotient(ctx, domain, &entry, &denominator, &mut ring)?);
            }
        }
    }
    Ok(Square::Solved((solution, guards)))
}

fn ratio(ctx: &Ctx<'_>, part: &super::Wide, norm: &super::Wide) -> Result<Rational, Error> {
    if let (super::Wide::Small(top), super::Wide::Small(bottom)) = (part, norm) {
        return Ok(Rational::from_i128_ratio(*top, *bottom)?);
    }
    Ok(Rational::new(
        part.to_integer(),
        norm.to_integer(),
        ctx.run(),
    )?)
}

/// Dense univariate inverse via an adjugate reconstructed over integer
/// coefficients. If S clears row denominators, A⁻¹ = (SA)⁻¹S, so each
/// column of the adjugate is multiplied by its corresponding row scale.
fn univariate_inverse(
    ctx: &Ctx<'_>,
    domain: &mut Domain<'_>,
    n: usize,
    degree: usize,
    entries: &[Polynomial],
    multipliers: &[Integer],
) -> Result<Option<Square>, Error> {
    let Some((adjugate, determinant)) =
        super::interpolate_inverse::adjugate(n, degree, entries, ctx.run())?
    else {
        return Ok(None);
    };
    if determinant.is_zero() {
        return Ok(Some(Square::Singular));
    }
    let value = domain.expression(ctx, &determinant, &product(ctx, multipliers)?)?;
    if determinant_is_zero(ctx, value)? {
        return Ok(Some(Square::Singular));
    }
    let multipliers: Vec<_> = multipliers.iter().map(super::Wide::from_integer).collect();
    let mut ring = None;
    let mut shared = super::lowest_terms::UnivariateQuotient::new(ctx, domain, &determinant)?;
    let mut inverse = Vec::with_capacity(adjugate.len());
    for (index, mut entry) in adjugate.into_iter().enumerate() {
        let multiplier = &multipliers[index % n];
        if !multiplier.is_one() {
            for (_, coefficient) in &mut entry.terms {
                coefficient.re = coefficient.re.multiply(multiplier, ctx.run())?;
            }
        }
        let fast = match shared.as_mut() {
            Some(shared) => shared.write(ctx, domain, &entry)?,
            None => None,
        };
        inverse.push(match fast {
            Some(value) => value,
            None => quotient(ctx, domain, &entry, &determinant, &mut ring)?,
        });
    }
    let guards = nonzero_condition(ctx, value)?.into_iter().collect();
    Ok(Some(Square::Solved((inverse, guards))))
}
