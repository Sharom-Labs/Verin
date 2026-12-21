//! The entry domain: matrices whose entries are polynomials in their
//! symbols and opaque generators (calls such as `sin(q(t))`, applications
//! such as `q(t)`) with Gaussian rational coefficients (numbers, `ⅈ`,
//! sums, products, natural powers) are read once into polynomials over the
//! Gaussian integers, computed on there with no expression built inside
//! the loops, and written back once.
//!
//! - [`read`]: entries into the domain (anything else stays on the
//!   expression path in `symbolic`);
//! - [`polynomial`]: the polynomials and their dense accumulator;
//! - [`sparse`]: the hash-map accumulator for large key spaces;
//! - [`elimination`]: fraction-free Gauss-Jordan (Bareiss) elimination;
//! - [`berkowitz`]: the division-free characteristic polynomial;
//! - [`echelon`]: the fraction-free row echelon form;
//! - [`adjugate`]: the division-free adjugate;
//! - [`power`]: matrix powers by repeated squaring.
//!
//! Every value is exact and every zero test decides polynomial identity:
//! `ⅈ² = −1` is part of the coefficient arithmetic, and symbols and
//! generators are independent indeterminates (see `read`).

pub(crate) mod adjugate;
pub(crate) mod berkowitz;
pub(crate) mod compute;
mod denominator;
mod determinant;
pub(crate) mod echelon;
pub(crate) mod elimination;
mod gaussian;
mod interpolate_determinant;
mod interpolate_inverse;
mod irreducible;
mod key_hash;
pub(crate) mod lowest_terms;
mod modular_power;
pub(crate) mod nilpotent;
pub(crate) mod polynomial;
pub(crate) mod power;
mod read;
mod sparse;

mod wide;

use verin_arithmetic::Dyadic;
use verin_execution::Run;
use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, Rational};

pub(crate) use gaussian::Gaussian;
use polynomial::{Arithmetic, Layout, Polynomial};
use read::{Reader, Terms, include_denominators};
pub(crate) use wide::Wide;

/// The domain of one computation: its variables, the `ⅈ` expression if the
/// entries use it, and the arithmetic.
pub(crate) struct Domain<'r> {
    pub(crate) variables: Vec<Expr>,
    imaginary: Option<Expr>,
    pub(crate) arithmetic: Arithmetic<'r>,
}

/// A matrix read into the domain, before denominators are cleared.
pub(crate) struct ReadMatrix<'r> {
    pub(crate) domain: Domain<'r>,
    pub(crate) rows: usize,
    pub(crate) columns: usize,
    terms: Vec<Terms>,
}

/// Which values a computation reaches, for the degree bounds of its keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reach {
    /// Minors and products of two minors (elimination).
    Minors,
    /// Products of up to `rows` entries (Berkowitz).
    Products,
    /// Products of up to this many entries (matrix powers).
    Power(u64),
}

/// Reads `entries` (`rows × columns`, row-major), or `None` if some entry
/// is not in the domain or the degrees are too large for it.
pub(crate) fn read_matrix<'r>(
    ctx: &Ctx<'r>,
    rows: usize,
    columns: usize,
    entries: &[Expr],
    reach: Reach,
) -> Result<Option<ReadMatrix<'r>>, Error> {
    let Some(read) = read_entries(ctx, entries)? else {
        return Ok(None);
    };
    Ok(read
        .packed_layout(rows, columns, reach)
        .map(|layout| read.pack(rows, columns, layout)))
}

struct ReadEntries<'c, 'r> {
    reader: Reader<'c, 'r>,
    terms: Vec<Terms>,
}

fn read_entries<'c, 'r>(
    ctx: &'c Ctx<'r>,
    entries: &[Expr],
) -> Result<Option<ReadEntries<'c, 'r>>, Error> {
    read_entries_with(ctx, entries, |reader, entry| reader.read(entry))
}

fn read_entries_with<'c, 'r>(
    ctx: &'c Ctx<'r>,
    entries: &[Expr],
    read: impl Fn(&mut Reader<'c, 'r>, Expr) -> Result<Option<Terms>, Error>,
) -> Result<Option<ReadEntries<'c, 'r>>, Error> {
    let mut reader = Reader {
        ctx,
        variables: Vec::new(),
        imaginary: None,
    };
    let mut terms = Vec::with_capacity(entries.len());
    for &entry in entries {
        match read(&mut reader, entry)? {
            Some(read) => terms.push(read),
            None => return Ok(None),
        }
    }
    Ok(Some(ReadEntries { reader, terms }))
}

impl<'r> ReadEntries<'_, 'r> {
    fn packed_layout(&self, rows: usize, columns: usize, reach: Reach) -> Option<Layout> {
        let count = self.reader.variables.len();
        let mut radices = Vec::with_capacity(count);
        for variable in 0..count {
            radices.push(radix(&self.terms, rows, columns, variable, reach)?);
        }
        Layout::new(radices)
    }

    fn pack(self, rows: usize, columns: usize, layout: Layout) -> ReadMatrix<'r> {
        ReadMatrix {
            domain: Domain {
                variables: self.reader.variables,
                imaginary: self.reader.imaginary,
                arithmetic: Arithmetic::new(layout, self.reader.ctx.run()),
            },
            rows,
            columns,
            terms: self.terms,
        }
    }
}

/// The degree of `variable` in an entry.
fn degree(entry: &Terms, variable: usize) -> u64 {
    entry
        .keys()
        .map(|exponents| u64::from(exponents.get(variable).copied().unwrap_or(0)))
        .max()
        .unwrap_or(0)
}

/// One more than the largest degree of `variable` the computation reaches.
/// A minor takes each row and each column at most once, so its degree is
/// at most the sum of the rows' (or the columns') largest degrees; a
/// Bareiss step multiplies two minors before dividing. Berkowitz's values
/// are sums of products of at most `rows` entries.
fn radix(
    terms: &[Terms],
    rows: usize,
    columns: usize,
    variable: usize,
    reach: Reach,
) -> Option<u64> {
    let bound = match reach {
        Reach::Minors => minor_degree(terms, rows, columns, variable).checked_mul(2)?,
        Reach::Products => {
            let largest = terms
                .iter()
                .map(|entry| degree(entry, variable))
                .max()
                .unwrap_or(0);
            largest.checked_mul(rows as u64)?
        }
        Reach::Power(exponent) => {
            let largest = terms
                .iter()
                .map(|entry| degree(entry, variable))
                .max()
                .unwrap_or(0);
            largest.checked_mul(exponent)?
        }
    };
    bound.checked_add(1)
}

/// An upper bound on the degree in any minor before multiplying by another minor.
fn minor_degree(terms: &[Terms], rows: usize, columns: usize, variable: usize) -> u64 {
    let at = |row: usize, column: usize| degree(&terms[row * columns + column], variable);
    let by_rows: u64 = (0..rows)
        .map(|row| {
            (0..columns)
                .map(|column| at(row, column))
                .max()
                .unwrap_or(0)
        })
        .sum();
    let by_columns: u64 = (0..columns)
        .map(|column| (0..rows).map(|row| at(row, column)).max().unwrap_or(0))
        .sum();
    by_rows.min(by_columns)
}

fn row_denominator(ctx: &Ctx<'_>, row: &[Terms]) -> Result<Integer, Error> {
    let mut lcm = Integer::ONE;
    for entry in row {
        include_denominators(&mut lcm, entry, ctx)?;
    }
    Ok(lcm)
}

impl<'r> ReadMatrix<'r> {
    /// Clear denominators without creating a monomial for each numeric entry.
    fn constant_rows(self, ctx: &Ctx<'_>) -> Result<(Domain<'r>, Vec<Gaussian>, Vec<Wide>), Error> {
        let mut entries = Vec::with_capacity(self.terms.len());
        let mut multipliers = Vec::with_capacity(self.rows);
        for row in self.terms.chunks(self.columns.max(1)) {
            let lcm = row_denominator(ctx, row)?;
            for entry in row {
                entries.push(constant_value(entry, &lcm, ctx.run())?);
            }
            multipliers.push(Wide::from_integer(&lcm));
        }
        Ok((self.domain, entries, multipliers))
    }

    /// [`ReadMatrix::whole`] for a matrix of numbers.
    fn constant_whole(self, ctx: &Ctx<'_>) -> Result<(Domain<'r>, Vec<Gaussian>, Integer), Error> {
        let lcm = row_denominator(ctx, &self.terms)?;
        let mut entries = Vec::with_capacity(self.terms.len());
        for entry in &self.terms {
            entries.push(constant_value(entry, &lcm, ctx.run())?);
        }
        Ok((self.domain, entries, lcm))
    }

    /// Each row multiplied by the least common multiple of its
    /// denominators: the integer entries and the multipliers.
    pub(crate) fn by_rows(
        self,
        ctx: &Ctx<'_>,
    ) -> Result<(Domain<'r>, Vec<Polynomial>, Vec<Integer>), Error> {
        let mut multipliers = Vec::with_capacity(self.rows);
        for row in 0..self.rows {
            let terms = &self.terms[row * self.columns..(row + 1) * self.columns];
            multipliers.push(row_denominator(ctx, terms)?);
        }
        let mut entries = Vec::with_capacity(self.terms.len());
        for (index, entry) in self.terms.iter().enumerate() {
            let multiplier = &multipliers[index / self.columns.max(1)];
            entries.push(self.domain.polynomial(entry, multiplier, ctx.run())?);
        }
        Ok((self.domain, entries, multipliers))
    }

    /// Every entry multiplied by the least common multiple `d` of all
    /// denominators: the integer entries and `d`.
    pub(crate) fn whole(
        self,
        ctx: &Ctx<'_>,
    ) -> Result<(Domain<'r>, Vec<Polynomial>, Integer), Error> {
        let mut lcm = Integer::ONE;
        for entry in &self.terms {
            include_denominators(&mut lcm, entry, ctx)?;
        }
        let mut entries = Vec::with_capacity(self.terms.len());
        for entry in &self.terms {
            entries.push(self.domain.polynomial(entry, &lcm, ctx.run())?);
        }
        Ok((self.domain, entries, lcm))
    }
}

impl Domain<'_> {
    /// `terms · multiplier`, whose coefficients are then integers.
    fn polynomial(
        &self,
        terms: &Terms,
        multiplier: &Integer,
        run: &Run,
    ) -> Result<Polynomial, Error> {
        let layout = &self.arithmetic.layout;
        let mut result = Vec::with_capacity(terms.len());
        for (exponents, (re, im)) in terms {
            let mut key = 0;
            for (variable, &exponent) in exponents.iter().enumerate() {
                key += layout.power_key(variable, u64::from(exponent));
            }
            result.push((
                key,
                Gaussian {
                    re: Wide::from_integer(&scaled(re, multiplier, run)?),
                    im: Wide::from_integer(&scaled(im, multiplier, run)?),
                },
            ));
        }
        result.sort_unstable_by_key(|term| std::cmp::Reverse(term.0));
        Ok(Polynomial { terms: result })
    }

    /// `polynomial / denominator` as an expanded expression.
    pub(crate) fn expression(
        &self,
        ctx: &Ctx<'_>,
        polynomial: &Polynomial,
        denominator: &Integer,
    ) -> Result<Expr, Error> {
        let mut parts = Vec::with_capacity(polynomial.terms.len());
        self.push_terms(ctx, polynomial, denominator, None, &mut parts)?;
        combine(ctx, BuiltinFunction::Add, &parts, 0)
    }

    /// Pushes the terms of `polynomial / denominator`, each times `extra`.
    pub(crate) fn push_terms(
        &self,
        ctx: &Ctx<'_>,
        polynomial: &Polynomial,
        denominator: &Integer,
        extra: Option<Expr>,
        parts: &mut Vec<Expr>,
    ) -> Result<(), Error> {
        let scale = CoefficientScale::new(denominator);
        let mut factors = Vec::with_capacity(self.variables.len() + 2);
        for (key, value) in &polynomial.terms {
            ctx.check()?;
            for (part, imaginary) in [(&value.re, false), (&value.im, true)] {
                if part.is_zero() {
                    continue;
                }
                let coefficient = scale.apply(part.to_integer(), ctx.run())?;
                parts.push(self.term(ctx, *key, coefficient, imaginary, extra, &mut factors)?);
            }
        }
        Ok(())
    }

    /// `re + im·ⅈ`.
    pub(crate) fn number(&self, ctx: &Ctx<'_>, re: Rational, im: Rational) -> Result<Expr, Error> {
        if im.is_zero() {
            return ctx.rational(re);
        }
        let unit = self.imaginary_unit(ctx)?;
        let imaginary = if im == Rational::ONE {
            unit
        } else {
            ctx.multiply(ctx.rational(im)?, unit)?
        };
        if re.is_zero() {
            Ok(imaginary)
        } else {
            ctx.add(ctx.rational(re)?, imaginary)
        }
    }

    /// `coefficient · ⅈ? · monomial(key)`.
    fn term(
        &self,
        ctx: &Ctx<'_>,
        key: u64,
        coefficient: Rational,
        imaginary: bool,
        extra: Option<Expr>,
        factors: &mut Vec<Expr>,
    ) -> Result<Expr, Error> {
        let layout = &self.arithmetic.layout;
        factors.clear();
        if coefficient != Rational::ONE {
            factors.push(rational_expression(ctx, coefficient)?);
        }
        if imaginary {
            factors.push(self.imaginary_unit(ctx)?);
        }
        for (variable, &symbol) in self.variables.iter().enumerate() {
            match layout.exponent(key, variable) {
                0 => {}
                1 => factors.push(symbol),
                exponent => factors
                    .push(ctx.power(symbol, ctx.integer(Integer::from_i64(exponent as i64))?)?),
            }
        }
        factors.extend(extra);
        combine(ctx, BuiltinFunction::Multiply, factors, 1)
    }

    fn imaginary_unit(&self, ctx: &Ctx<'_>) -> Result<Expr, Error> {
        match self.imaginary {
            Some(unit) => Ok(unit),
            None => ctx.power(
                ctx.integer(Integer::from_i64(-1))?,
                ctx.rational(Rational::new(
                    Integer::ONE,
                    Integer::from_i64(2),
                    ctx.run(),
                )?)?,
            ),
        }
    }
}

/// An exact scale shared across the coefficients of one entry. Binary
/// denominators can be normalized by shifts, with no per-term integer gcd.
enum CoefficientScale<'a> {
    Unit,
    Binary(i64),
    General(&'a Integer),
}

impl<'a> CoefficientScale<'a> {
    fn new(denominator: &'a Integer) -> Self {
        if let Some(word) = denominator.to_i64() {
            return match word {
                1 => Self::Unit,
                word if word > 0 && (word as u64).is_power_of_two() => {
                    Self::Binary(-i64::from(word.trailing_zeros()))
                }
                _ => Self::General(denominator),
            };
        }
        let limbs = denominator.magnitude_limbs();
        if let Some((leading, rest)) = limbs.split_last()
            && !denominator.is_negative()
            && leading.is_power_of_two()
            && rest.iter().all(|&limb| limb == 0)
            && let Ok(shift) = i64::try_from(denominator.bit_length() - 1)
        {
            Self::Binary(-shift)
        } else {
            Self::General(denominator)
        }
    }

    fn apply(&self, coefficient: Integer, run: &Run) -> Result<Rational, Error> {
        Ok(match self {
            Self::Unit => Rational::from_integer(coefficient),
            Self::Binary(exponent) => Dyadic::from_parts(coefficient, *exponent)?.to_rational(),
            Self::General(denominator) => Rational::new(coefficient, (*denominator).clone(), run)?,
        })
    }
}

/// A constant entry times `multiplier`, a multiple of its denominators.
fn constant_value(entry: &Terms, multiplier: &Integer, run: &Run) -> Result<Gaussian, Error> {
    Ok(match entry.first_key_value() {
        Some((_, (re, im))) => Gaussian {
            re: Wide::from_integer(&scaled(re, multiplier, run)?),
            im: Wide::from_integer(&scaled(im, multiplier, run)?),
        },
        None => Gaussian::ZERO,
    })
}

fn scaled(value: &Rational, multiplier: &Integer, run: &Run) -> Result<Integer, Error> {
    if value.is_zero() {
        return Ok(Integer::ZERO);
    }
    if *multiplier == Integer::ONE {
        return Ok(value.numerator().clone());
    }
    let denominator = value.denominator();
    if let (Some(top), Some(bottom), Some(numerator)) = (
        multiplier.to_i64(),
        denominator.to_i64(),
        value.numerator().to_i64(),
    ) && (top as u64).is_power_of_two()
        && (bottom as u64).is_power_of_two()
    {
        // Both denominators are positive and the row multiplier is a
        // multiple of the coefficient's denominator. All three words
        // fit in i64, so the scaled value fits in i128.
        let shift = top.trailing_zeros() - bottom.trailing_zeros();
        return Ok(Integer::from_i128(i128::from(numerator) << shift));
    }
    let (factor, _) = multiplier.divide_floor(denominator, run)?;
    Ok(value.numerator().multiply(&factor, run)?)
}

pub(crate) fn rational_expression(ctx: &Ctx<'_>, value: Rational) -> Result<Expr, Error> {
    if value.is_integer() {
        ctx.integer(value.numerator().clone())
    } else {
        ctx.rational(value)
    }
}

fn combine(
    ctx: &Ctx<'_>,
    function: BuiltinFunction,
    parts: &[Expr],
    empty: i64,
) -> Result<Expr, Error> {
    match parts {
        [] => ctx.integer(Integer::from_i64(empty)),
        [only] => Ok(*only),
        _ => ctx.construct_builtin(function, parts),
    }
}
