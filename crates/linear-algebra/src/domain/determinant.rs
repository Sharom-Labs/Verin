//! Division-free determinant for small polynomial matrices that don't fit the
//! Bareiss key. A prefix minor is indexed by the set of columns it takes:
//! expand on its last row, sharing each smaller minor among its parents.
//! Unlike Berkowitz, this never builds unrelated characteristic coefficients.

use std::collections::{HashMap, hash_map::Entry};

use verin_kernel::{
    BuiltinFunction, CanonicalPolynomialCalls, Ctx, Error, ErrorKind, Expr, FactBits, Integer,
    NodeKind, Rational,
};

use super::read::include_denominators;
use super::read::{Reader, Terms};
use super::{CoefficientScale, Gaussian, ReadEntries, Wide, combine, rational_expression, scaled};

// The route is exponential in the number of columns, even for sparse inputs.
// Bound both the subset table and (before computing any minors) the number of
// monomial pairs it can visit. Larger cases use the general determinant path.
const MAX_SUBSETS: usize = 1 << 10;
const MAX_PRODUCTS: usize = 2_000_000;
// The signed-support writer never builds prefix minors. Its space and work
// are proportional to the number of leaves, not to the sum over all minors.
const MAX_UNIT_TERMS: usize = 1 << 22;

type Polynomial = HashMap<u128, Gaussian>;
type EntryPolynomial = Vec<(u128, Gaussian)>;

pub(super) fn wide(
    ctx: &Ctx<'_>,
    read: ReadEntries<'_, '_>,
    n: usize,
) -> Result<Option<Expr>, Error> {
    if n == 0 || n >= usize::BITS as usize || (1usize << n) > MAX_SUBSETS {
        return Ok(None);
    }
    let ReadEntries {
        reader,
        terms: entries,
    } = read;
    let Some(mut layout) = Layout::new(&entries, n, reader.variables.len()) else {
        return Ok(None);
    };
    let (work, total) = product_bounds(&entries, n);
    let all = work.len() - 1;
    let canonical = if (1024..=MAX_UNIT_TERMS).contains(&work[all])
        && reader.imaginary.is_none()
        && layout.widths.iter().all(|&width| width == 1)
        && let Some(calls) = ctx.canonical_polynomial_calls()
        && finite_symbols(ctx, &reader.variables)?
    {
        layout.order_symbols(ctx, &reader.variables);
        Some(calls)
    } else {
        None
    };
    if total > MAX_PRODUCTS && canonical.is_none() {
        return Ok(None);
    }
    let mut scale = Integer::ONE;
    let mut polynomials = Vec::with_capacity(entries.len());
    for row in entries.chunks_exact(n) {
        let mut denominator = Integer::ONE;
        for term in row {
            include_denominators(&mut denominator, term, ctx)?;
        }
        scale = scale.multiply(&denominator, ctx.run())?;
        for terms in row {
            let mut encoded = Vec::with_capacity(terms.len());
            for (powers, (real, imaginary)) in terms {
                let key = powers
                    .iter()
                    .zip(&layout.positions)
                    .fold(0, |key, (&power, &shift)| {
                        key | (u128::from(power) << shift)
                    });
                encoded.push((
                    key,
                    Gaussian {
                        re: Wide::from_integer(&scaled(real, &denominator, ctx.run())?),
                        im: Wide::from_integer(&scaled(imaginary, &denominator, ctx.run())?),
                    },
                ));
            }
            polynomials.push(encoded);
        }
    }
    if scale == Integer::ONE
        && let Some(calls) = &canonical
        && let Some(value) = unit_determinant(ctx, calls, &reader, &layout, &polynomials, n, &work)?
    {
        return Ok(Some(value));
    }
    if total > MAX_PRODUCTS {
        return Ok(None);
    }
    let mut writer = Writer::new(ctx, reader, layout, &scale, canonical);
    if work[all] >= 1024 && disjoint_products(&polynomials, &writer.layout) {
        writer.terms.reserve(work[all]);
        let choices = suffix_choices(n, &polynomials, work.len());
        stream(
            ctx,
            n,
            (&polynomials, &choices),
            all,
            0,
            Gaussian::ONE,
            &mut |key, coefficient| writer.term(key, coefficient),
        )?;
    } else {
        let result = minors(ctx, n, &polynomials, &work)?;
        let mut ordered: Vec<_> = result.into_iter().collect();
        ordered.sort_unstable_by_key(|(key, _)| *key);
        writer.terms.reserve(ordered.len());
        for (key, coefficient) in ordered {
            writer.term(key, coefficient)?;
        }
    }
    Ok(Some(writer.finish()?))
}

/// For signed square-free monomials with private factors, the coefficients
/// come only from permutation and entry signs. With uniform degree within
/// each row, the expanded result is homogeneous.
/// Collect only its supports, ordered by their bits rather than by traversing
/// a stored expression. The output is still the ordinary expanded sum.
fn unit_determinant(
    ctx: &Ctx<'_>,
    calls: &CanonicalPolynomialCalls<'_, '_>,
    reader: &Reader<'_, '_>,
    layout: &Layout,
    entries: &[EntryPolynomial],
    n: usize,
    work: &[usize],
) -> Result<Option<Expr>, Error> {
    let mut used = 0u128;
    let mut shared = 0u128;
    let mut degree = 0;
    let mut factors = Vec::with_capacity(entries.len());
    for row in entries.chunks_exact(n) {
        let mut row_degree = None;
        for terms in row {
            match terms.as_slice() {
                [] => factors.push((0, false)),
                [(key, coefficient)] if *key != 0 && coefficient.is_real() => {
                    let d = key.count_ones();
                    if *row_degree.get_or_insert(d) != d {
                        return Ok(None);
                    }
                    let negative = match coefficient.re {
                        Wide::Small(1) => false,
                        Wide::Small(-1) => true,
                        _ => return Ok(None),
                    };
                    shared |= used & key;
                    used |= key;
                    factors.push((key.reverse_bits(), negative));
                }
                _ => return Ok(None),
            }
        }
        degree += row_degree.unwrap_or(0);
    }
    // At least one factor belongs to this entry only. Each resulting
    // support then records exactly which entries were selected.
    if factors
        .iter()
        .any(|&(bits, _)| bits != 0 && bits & !shared.reverse_bits() == 0)
    {
        return Ok(None);
    }
    let variables: Vec<_> = layout.variable_at_bit[..reader.variables.len()]
        .iter()
        .map(|&variable| reader.variables[variable])
        .collect();
    let Some(products) = calls.unit_products(&variables, degree)? else {
        return Ok(None);
    };
    let all = work.len() - 1;
    let mut row_order = separated_rows(&factors, n);
    if row_order.is_none() {
        // A column-separated matrix has the same determinant as its
        // transpose and admits the same ordered traversal there.
        let transposed: Vec<_> = (0..n * n).map(|i| factors[(i % n) * n + i / n]).collect();
        row_order = separated_rows(&transposed, n);
        if row_order.is_some() {
            factors = transposed;
        }
    }
    let mut negative = false;
    if let Some(order) = &row_order {
        negative = order.iter().enumerate().fold(false, |sign, (i, row)| {
            sign ^ (order[..i].iter().filter(|other| *other > row).count() % 2 != 0)
        });
        factors = order
            .iter()
            .flat_map(|&row| factors[row * n..][..n].iter().copied())
            .collect();
    }
    let (choices, mut counts) = signed_choices(n, &factors, work.len(), row_order.is_some());
    debug_assert_eq!(counts.iter().sum::<usize>(), work[all]);
    if negative {
        counts.swap(0, 1);
    }
    let mut supports = counts.map(Vec::with_capacity);
    let masks: Vec<_> = factors.into_iter().map(|(bits, _)| bits).collect();
    let mut visited = 0;
    signed_matchings(
        ctx,
        n,
        (&masks, &choices),
        all,
        (0, negative),
        &mut visited,
        &mut supports,
    )?;
    if row_order.is_none() {
        for keys in &mut supports {
            keys.sort_unstable();
        }
    }
    Ok(Some(products.sum(&supports[1], &supports[0])?))
}

/// If each row occupies a separate interval of structural factor ranks,
/// the first differing row decides the order of two complete supports.
/// Visit those rows from most to least significant to emit sorted supports
/// straight from the matching traversal, even when columns are permuted.
fn separated_rows(factors: &[(u128, bool)], n: usize) -> Option<Vec<usize>> {
    let mut rows: Vec<_> = factors
        .chunks_exact(n)
        .enumerate()
        .map(|(row, entries)| (row, entries.iter().fold(0u128, |bits, e| bits | e.0)))
        .collect();
    rows.sort_unstable_by_key(|&(_, bits)| bits.leading_zeros());
    if rows.last()?.1 == 0
        || !rows
            .windows(2)
            .all(|pair| pair[0].1.trailing_zeros() > pair[1].1.ilog2())
    {
        return None;
    }
    Some(rows.into_iter().map(|(row, _)| row).collect())
}

/// Pack viable columns in traversal order for each suffix. Five bits
/// hold the column plus one (zero terminates) and the combined entry and
/// permutation sign. Count both signs to reserve the exact output space.
fn signed_choices(
    n: usize,
    factors: &[(u128, bool)],
    subsets: usize,
    ordered: bool,
) -> (Vec<u64>, [usize; 2]) {
    let mut choices = vec![0; subsets];
    let mut counts = vec![[0; 2]; subsets];
    counts[0][0] = 1;
    let orders: Vec<_> = factors
        .chunks_exact(n)
        .map(|row| {
            let mut order: Vec<_> = (0..n).filter(|&column| row[column].0 != 0).collect();
            if ordered {
                order.sort_unstable_by_key(|&column| row[column].0);
            }
            order
        })
        .collect();
    for available in 1..subsets {
        let row = n - available.count_ones() as usize;
        for &column in orders[row].iter().rev() {
            let bit = 1 << column;
            let tail = available ^ bit;
            if available & bit != 0 && (tail == 0 || choices[tail] != 0) {
                let odd = (available & (bit - 1)).count_ones() & 1 != 0;
                let negative = odd ^ factors[row * n + column].1;
                choices[available] =
                    (choices[available] << 5) | (u64::from(negative) << 4) | (column as u64 + 1);
                let [positive, negative_tail] = counts[tail];
                counts[available][usize::from(negative)] += positive;
                counts[available][usize::from(!negative)] += negative_tail;
            }
        }
    }
    (choices, counts[subsets - 1])
}

fn signed_matchings(
    ctx: &Ctx<'_>,
    n: usize,
    (factors, choices): (&[u128], &[u64]),
    available: usize,
    (support, negative): (u128, bool),
    visited: &mut usize,
    output: &mut [Vec<u128>; 2],
) -> Result<(), Error> {
    if available == 0 {
        *visited += 1;
        if (*visited).is_multiple_of(256) {
            ctx.check()?;
        }
        output[usize::from(negative)].push(support);
        return Ok(());
    }
    let row = (n - available.count_ones() as usize) * n;
    let mut next = choices[available];
    while next != 0 {
        let column = (next as usize & 15) - 1;
        let sign = next & 16 != 0;
        next >>= 5;
        signed_matchings(
            ctx,
            n,
            (factors, choices),
            available ^ (1 << column),
            (support | factors[row + column], negative ^ sign),
            visited,
            output,
        )?;
    }
    Ok(())
}

/// The raw construction capability is only valid for the standard rules
/// on ordinary finite scalars, with no power or other call as a factor.
fn finite_symbols(ctx: &Ctx<'_>, variables: &[Expr]) -> Result<bool, Error> {
    for &symbol in variables {
        let facts = ctx.facts(symbol)?;
        if ctx.node_kind(symbol)? != NodeKind::Symbol
            || !facts.is_finite_scalar()
            || facts
                .bits
                .contains(FactBits::ZERO | FactBits::HAS_PATTERN_VARIABLE)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// If each nonzero entry is a single monomial with a private variable,
/// the exponent vector identifies every selected entry. There can be no
/// repeated monomials to merge in any minor.
fn disjoint_products(entries: &[EntryPolynomial], layout: &Layout) -> bool {
    let mut used = 0u128;
    let mut shared = 0u128;
    let mut supports = Vec::with_capacity(entries.len());
    for entry in entries {
        let [(key, _)] = entry.as_slice() else {
            if entry.is_empty() {
                continue;
            }
            return false;
        };
        let support = layout
            .factors(*key)
            .fold(0u128, |set, (var, _)| set | (1u128 << var));
        shared |= used & support;
        used |= support;
        supports.push(support);
    }
    supports.into_iter().all(|support| support & !shared != 0)
}

/// Viable first columns for every suffix. Skipping dead ends gives an
/// output-sensitive traversal even when zeros forbid many matchings.
fn suffix_choices(n: usize, entries: &[EntryPolynomial], subsets: usize) -> Vec<usize> {
    let mut choices = vec![0; subsets];
    for available in 1..subsets {
        let row = (n - available.count_ones() as usize) * n;
        let mut viable = 0;
        for (column, bit) in columns(available) {
            let tail = available ^ bit;
            if !entries[row + column].is_empty() && (tail == 0 || choices[tail] != 0) {
                viable |= bit;
            }
        }
        choices[available] = viable;
    }
    choices
}

/// The cofactor expansion along successive rows, retaining only this
/// branch's monomial. No table of intermediate or final coefficients.
fn stream(
    ctx: &Ctx<'_>,
    n: usize,
    (entries, choices): (&[EntryPolynomial], &[usize]),
    available: usize,
    key: u128,
    coefficient: Gaussian,
    emit: &mut impl FnMut(u128, Gaussian) -> Result<(), Error>,
) -> Result<(), Error> {
    if available == 0 {
        return emit(key, coefficient);
    }
    let row = (n - available.count_ones() as usize) * n;
    for (column, bit) in columns(choices[available]) {
        if let [(factor_key, factor)] = entries[row + column].as_slice() {
            ctx.check()?;
            let mut product = coefficient.multiply(factor, ctx.run())?;
            if !(available & (bit - 1)).count_ones().is_multiple_of(2) {
                product = product.negate();
            }
            stream(
                ctx,
                n,
                (entries, choices),
                available ^ bit,
                key + factor_key,
                product,
                emit,
            )?;
        }
    }
    Ok(())
}

/// Number of unreduced monomials at each subset, counted by the same
/// recurrence as the determinant but with the term counts and no signs.
fn product_bounds(entries: &[Terms], n: usize) -> (Vec<usize>, usize) {
    let mut sizes = vec![0usize; 1 << n];
    sizes[0] = 1;
    let mut work = 0usize;
    for subset in 1..sizes.len() {
        let row = subset.count_ones() as usize - 1;
        let mut terms = 0usize;
        for (column, bit) in columns(subset) {
            terms = terms.saturating_add(
                sizes[subset ^ bit].saturating_mul(entries[row * n + column].len()),
            );
        }
        work = work.saturating_add(terms);
        sizes[subset] = terms;
    }
    (sizes, work)
}

fn columns(mut subset: usize) -> impl Iterator<Item = (usize, usize)> {
    std::iter::from_fn(move || {
        if subset == 0 {
            return None;
        }
        let column = subset.trailing_zeros() as usize;
        let bit = 1 << column;
        subset ^= bit;
        Some((column, bit))
    })
}

fn minors(
    ctx: &Ctx<'_>,
    n: usize,
    entries: &[EntryPolynomial],
    work: &[usize],
) -> Result<Polynomial, Error> {
    let mut previous = vec![Polynomial::new(); work.len()];
    previous[0].insert(0, Gaussian::ONE);
    for size in 1..=n {
        let row = (size - 1) * n;
        let mut current = vec![Polynomial::new(); work.len()];
        for (subset, minor) in current.iter_mut().enumerate() {
            if subset.count_ones() as usize != size || work[subset] == 0 {
                continue;
            }
            ctx.check()?;
            // The preflight counts unreduced terms, not distinct monomials.
            // Avoid allocating at that upper bound when many terms can cancel.
            minor.reserve(work[subset].min(256));
            for (index, (column, bit)) in columns(subset).enumerate() {
                let negative = (size + index).is_multiple_of(2);
                for (factor_key, factor) in &entries[row + column] {
                    for (key, coefficient) in &previous[subset ^ bit] {
                        ctx.check()?;
                        let mut product = coefficient.multiply(factor, ctx.run())?;
                        if negative {
                            product = product.negate();
                        }
                        match minor.entry(key + factor_key) {
                            Entry::Vacant(entry) => {
                                entry.insert(product);
                            }
                            Entry::Occupied(mut entry) => {
                                let combined = entry.get().add(&product);
                                if combined.is_zero() {
                                    entry.remove();
                                } else {
                                    *entry.get_mut() = combined;
                                }
                            }
                        }
                    }
                }
            }
        }
        previous = current;
    }
    Ok(previous.pop().unwrap_or_default())
}

/// Each monomial in a minor takes at most one entry per row and per column.
/// The field bounds therefore cover every sum of keys below, without carries.
struct Layout {
    positions: Vec<u32>,
    widths: Vec<u32>,
    variable_at_bit: [usize; 128],
}

impl Layout {
    fn new(entries: &[Terms], n: usize, variables: usize) -> Option<Self> {
        let mut layout = Self {
            positions: Vec::with_capacity(variables),
            widths: Vec::with_capacity(variables),
            variable_at_bit: [0; 128],
        };
        let mut shift = 0;
        for variable in 0..variables {
            let bound = super::minor_degree(entries, n, n, variable);
            let width = (u64::BITS - bound.leading_zeros()).max(1);
            if shift + width > u128::BITS {
                return None;
            }
            layout.positions.push(shift);
            layout.widths.push(width);
            layout.variable_at_bit[shift as usize..(shift + width) as usize].fill(variable);
            shift += width;
        }
        Some(layout)
    }

    /// For single-bit fields, the trailing-zero scan directly gives
    /// the order of distinct factors in the canonical product.
    fn order_symbols(&mut self, ctx: &Ctx<'_>, variables: &[Expr]) {
        let ordered = &mut self.variable_at_bit[..variables.len()];
        ordered.sort_unstable_by(|&a, &b| ctx.compare(variables[a], variables[b]));
        for (rank, &variable) in ordered.iter().enumerate() {
            self.positions[variable] = rank as u32;
        }
    }

    fn factors(&self, mut key: u128) -> impl Iterator<Item = (usize, u64)> + '_ {
        std::iter::from_fn(move || {
            if key == 0 {
                return None;
            }
            let variable = self.variable_at_bit[key.trailing_zeros() as usize];
            let shift = self.positions[variable];
            let mask = (1u128 << self.widths[variable]) - 1;
            let exponent = ((key >> shift) & mask) as u64;
            key &= !(mask << shift);
            Some((variable, exponent))
        })
    }
}

struct Writer<'c, 'r, 'd> {
    ctx: &'c Ctx<'r>,
    reader: Reader<'c, 'r>,
    layout: Layout,
    scale: CoefficientScale<'d>,
    canonical: Option<CanonicalPolynomialCalls<'c, 'r>>,
    factors: Vec<Expr>,
    terms: Vec<Expr>,
}

impl<'c, 'r, 'd> Writer<'c, 'r, 'd> {
    fn new(
        ctx: &'c Ctx<'r>,
        reader: Reader<'c, 'r>,
        layout: Layout,
        denominator: &'d Integer,
        canonical: Option<CanonicalPolynomialCalls<'c, 'r>>,
    ) -> Self {
        Self {
            ctx,
            reader,
            layout,
            scale: CoefficientScale::new(denominator),
            canonical,
            factors: Vec::new(),
            terms: Vec::new(),
        }
    }

    fn term(&mut self, key: u128, coefficient: Gaussian) -> Result<(), Error> {
        let ctx = self.ctx;
        ctx.check()?;
        for (part, imaginary) in [(&coefficient.re, false), (&coefficient.im, true)] {
            if part.is_zero() {
                continue;
            }
            self.factors.clear();
            let value = self.scale.apply(part.to_integer(), ctx.run())?;
            if value != Rational::ONE {
                self.factors.push(rational_expression(ctx, value)?);
            }
            if imaginary {
                // Only input containing i can produce an imaginary coefficient.
                self.factors.push(self.reader.imaginary.ok_or_else(|| {
                    Error::new(
                        ErrorKind::Internal,
                        "determinant produced an imaginary coefficient without an imaginary entry",
                    )
                })?);
            }
            if let Some(calls) = &self.canonical {
                debug_assert!(!imaginary);
                let mut remaining = key;
                while remaining != 0 {
                    let variable = self.layout.variable_at_bit[remaining.trailing_zeros() as usize];
                    self.factors.push(self.reader.variables[variable]);
                    remaining &= remaining - 1;
                }
                if self.factors.len() >= 2 {
                    self.terms
                        .push(calls.call(BuiltinFunction::Multiply, &self.factors)?);
                    continue;
                }
            } else {
                for (variable, exponent) in self.layout.factors(key) {
                    let base = self.reader.variables[variable];
                    self.factors.push(if exponent == 1 {
                        base
                    } else {
                        ctx.power(base, ctx.integer(Integer::from_u64(exponent))?)?
                    });
                }
            }
            self.terms
                .push(combine(ctx, BuiltinFunction::Multiply, &self.factors, 1)?);
        }
        Ok(())
    }

    fn finish(self) -> Result<Expr, Error> {
        combine(self.ctx, BuiltinFunction::Add, &self.terms, 0)
    }
}
