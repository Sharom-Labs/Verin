//! Change of order for a small finite quotient over Q (FGLM). Standard
//! monomials of the known basis are coordinates. Enumerate monomials in the
//! target order, keeping the first independent images. A dependency gives a
//! monic relation in the ideal; no multiple of its leader is visited again.

use std::collections::{BTreeSet, HashMap};

mod modular;
mod wide;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;

use crate::{Monomial, PolynomialError};

use super::coefficients::{Coefficients, Integers};
use super::is_zero_dimensional;
use super::reduction::{Element, remove_content};
use super::sparse::Sparse;

// Bound the dense linear algebra and the temporary normal-form table, not the
// size or shape of the input. Larger quotients use the modular conversion
// below when in shape position, and direct Buchberger otherwise.
pub(super) const DIMENSION_LIMIT: usize = 64;
// Quotients above the caller's limit, in shape position, are converted
// modulo primes and checked exactly; word images bound memory, not the input.
const MODULAR_LIMIT: usize = 4096;
const NORMAL_FORM_LIMIT: usize = 8192;
const DEPTH_LIMIT: usize = 256;

pub(super) type Basis = Vec<Sparse<Integer>>;
type Row = Vec<Rational>;

pub(super) fn lex_basis(
    source: &[Element<Integer>],
    width: usize,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    let generators: Vec<_> = source.iter().map(|g| g.polynomial.clone()).collect();
    lex_basis_bounded(source, &generators, width, DIMENSION_LIMIT, run)
}

/// `generators` generate the same ideal as the reduced graded `source`;
/// the exact check of a modular conversion reduces them.
pub(super) fn lex_basis_bounded(
    source: &[Element<Integer>],
    generators: &[Sparse<Integer>],
    width: usize,
    dimension_limit: usize,
    run: &Run,
) -> Result<Option<Basis>, PolynomialError> {
    if source.len() == 1 && source[0].polynomial.is_constant() {
        return Ok(Some(vec![source[0].polynomial.clone()]));
    }
    let leaders: Vec<_> = source
        .iter()
        .map(|g| Monomial::from_slice(&g.polynomial.leading()[1..]))
        .collect();
    if !is_zero_dimensional(&leaders) {
        return Ok(None);
    }
    let unit = vec![0; width];
    let mut staircase = vec![unit.clone()];
    let mut positions = HashMap::from([(unit.clone(), 0)]);
    let mut index = 0;
    while index < staircase.len() {
        run.check()?;
        let row = staircase[index].clone();
        for next in children(&row)? {
            if !source
                .iter()
                .any(|g| super::sparse::divides(g.polynomial.leading(), &next))
                && !positions.contains_key(&next)
            {
                if staircase.len() == dimension_limit.max(MODULAR_LIMIT) {
                    return Ok(None);
                }
                positions.insert(next.clone(), staircase.len());
                staircase.push(next);
            }
        }
        index += 1;
    }
    let dimension = positions.len();
    let allow_exact = dimension <= dimension_limit;
    if !allow_exact && !(width >= 5 && dimension <= super::shape::WIDE_LIMIT) {
        return modular::shape_basis(source, &positions, generators, width, run);
    }
    let fallback_positions = (!allow_exact).then(|| positions.clone());
    let mut forms = NormalForms::new(source, positions, width, run)?;
    if let Some(result) =
        super::shape::basis(&mut forms, &staircase, source, width, allow_exact, run)?
    {
        return Ok(Some(result));
    }
    if let Some(positions) = fallback_positions {
        return modular::shape_basis(source, &positions, generators, width, run);
    }

    // Lex compares only the exponents, without the total degree.
    let key = |row: &[u32]| row[1..].to_vec();
    let mut queue = BTreeSet::from([(key(&unit), unit)]);
    let mut standard = Vec::with_capacity(dimension);
    let mut pivots: Vec<Pivot> = Vec::with_capacity(dimension);
    let mut result: Basis = Vec::new();
    let ring = Integers { run };
    while let Some((_, unit)) = queue.pop_first() {
        run.check()?;
        if result
            .iter()
            .any(|g| super::sparse::divides(g.leading(), &unit))
        {
            continue;
        }
        let Some((mut row, scale)) = forms.integral(&unit)? else {
            return Ok(None);
        };
        let mut combination = vec![Integer::ZERO; standard.len() + 1];
        combination[standard.len()] = scale;
        for pivot in &pivots {
            if row[pivot.column].is_zero() {
                continue;
            }
            let (s, t) = ring.elimination(&row[pivot.column], &pivot.row[pivot.column])?;
            eliminate(&mut row, &pivot.row, s.as_ref(), &t, &ring)?;
            eliminate(&mut combination, &pivot.combination, s.as_ref(), &t, &ring)?;
        }
        if let Some(column) = row.iter().position(|c| !c.is_zero()) {
            // Keep each pivot primitive across both its image and its lift.
            let mut common = row[column].abs();
            for c in row[column + 1..].iter().chain(&combination) {
                if common == Integer::ONE {
                    break;
                }
                if !c.is_zero() {
                    common = common.gcd(c, run)?;
                }
            }
            if common != Integer::ONE {
                for c in row[column..].iter_mut().chain(&mut combination) {
                    if !c.is_zero() {
                        *c = ring.divide_exact(c, &common)?;
                    }
                }
            }
            pivots.push(Pivot {
                column,
                row,
                combination,
            });
            for next in children(&unit)? {
                queue.insert((key(&next), next));
            }
            standard.push(unit);
        } else {
            let mut relation = Sparse::with_capacity(width, combination.len());
            relation.push(&unit, combination.pop().expect("leading coefficient"));
            for (m, c) in standard.iter().zip(combination).rev() {
                if !c.is_zero() {
                    relation.push(m, c);
                }
            }
            remove_content(&ring, &mut relation)?;
            result.push(relation);
        }
    }
    // Each relation has zero image by the exact column operations. Queue
    // pruning visits every monomial not divisible by a relation's lead;
    // these survivors are independent and must exhaust the source quotient.
    // Thus the relations generate the same ideal and are a reduced basis.
    if standard.len() != dimension {
        return Ok(None);
    }
    result.reverse();
    Ok(Some(result))
}

fn children(row: &[u32]) -> Result<impl Iterator<Item = Vec<u32>> + '_, PolynomialError> {
    let degree = row[0]
        .checked_add(1)
        .ok_or(PolynomialError::ExponentOverflow)?;
    Ok((1..row.len()).map(move |i| {
        let mut next = row.to_vec();
        next[0] = degree;
        next[i] += 1; // Each exponent is at most the total degree.
        next
    }))
}

struct Pivot {
    column: usize,
    row: Vec<Integer>,
    combination: Vec<Integer>,
}

fn integral_row(row: &Row, run: &Run) -> Result<(Vec<Integer>, Integer), PolynomialError> {
    let ring = Integers { run };
    let mut denominator = Integer::ONE;
    for x in row {
        let d = x.denominator();
        if d != &Integer::ONE && d != &denominator {
            let gcd = denominator.gcd(d, run)?;
            denominator = ring.divide_exact(&denominator, &gcd)?.multiply(d, run)?;
        }
    }
    let mut numerators = Vec::with_capacity(row.len());
    for x in row {
        numerators.push(if x.is_zero() {
            Integer::ZERO
        } else {
            x.numerator()
                .multiply(&ring.divide_exact(&denominator, x.denominator())?, run)?
        });
    }
    Ok((numerators, denominator))
}

fn eliminate(
    result: &mut [Integer],
    row: &[Integer],
    scale: Option<&Integer>,
    factor: &Integer,
    ring: &Integers<'_>,
) -> Result<(), PolynomialError> {
    for (i, out) in result.iter_mut().enumerate() {
        if let Some(value) = row.get(i).filter(|c| !c.is_zero()) {
            *out = ring.scaled_sum(scale, out, factor, &value.negate())?;
        } else if !out.is_zero()
            && let Some(scale) = scale
        {
            *out = out.multiply(scale, ring.run())?;
        }
    }
    Ok(())
}

fn subtract_multiple(
    result: &mut Row,
    row: &Row,
    factor: &Rational,
    run: &Run,
) -> Result<(), PolynomialError> {
    if !factor.is_zero() {
        for (out, value) in result.iter_mut().zip(row) {
            if !value.is_zero() {
                *out = out.subtract(&factor.multiply(value, run)?, run)?;
            }
        }
    }
    Ok(())
}

pub(super) struct NormalForms<'a>(FormKind<'a>);

enum FormKind<'a> {
    Small(SmallForms<'a>),
    Wide(wide::Forms<'a>),
}

impl<'a> NormalForms<'a> {
    fn new(
        source: &'a [Element<Integer>],
        positions: HashMap<Vec<u32>, usize>,
        width: usize,
        run: &'a Run,
    ) -> Result<Self, PolynomialError> {
        if positions.len() > DIMENSION_LIMIT {
            return Ok(Self(FormKind::Wide(wide::Forms::new(
                source, positions, run,
            ))));
        }
        let mut rules = Vec::with_capacity(source.len());
        for g in source {
            // Preserve the source order even when the variable permutation has
            // already been undone on the exponents.
            let g = &g.polynomial;
            let mut rule = Sparse::with_capacity(width, g.len());
            for i in 0..g.len() {
                rule.push(
                    g.row(i),
                    Rational::new(g.coefficients[i].clone(), g.coefficients[0].clone(), run)?,
                );
            }
            rules.push(rule);
        }

        Ok(Self(FormKind::Small(SmallForms {
            rules,
            positions,
            cache: HashMap::new(),
            run,
        })))
    }

    pub(super) fn remember_last_axis(
        &mut self,
        powers: impl Iterator<Item = (Vec<Integer>, Integer)>,
        columns: impl Iterator<Item = Vec<Integer>>,
        denominator: Integer,
    ) {
        if let FormKind::Wide(forms) = &mut self.0 {
            forms.remember_last_axis(powers, columns, denominator);
        }
    }

    pub(super) fn integral(
        &mut self,
        key: &[u32],
    ) -> Result<Option<(Vec<Integer>, Integer)>, PolynomialError> {
        match &mut self.0 {
            FormKind::Small(forms) => forms
                .of(key, 0)?
                .map(|row| integral_row(&row, forms.run))
                .transpose(),
            FormKind::Wide(forms) => forms.integral(key),
        }
    }
}

struct SmallForms<'a> {
    rules: Vec<Sparse<Rational>>,
    positions: HashMap<Vec<u32>, usize>,
    cache: HashMap<Vec<u32>, Row>,
    run: &'a Run,
}

impl SmallForms<'_> {
    fn of(&mut self, key: &[u32], depth: usize) -> Result<Option<Row>, PolynomialError> {
        if let Some(&at) = self.positions.get(key) {
            let mut v = vec![Rational::ZERO; self.positions.len()];
            v[at] = Rational::ONE;
            return Ok(Some(v));
        }
        if let Some(row) = self.cache.get(key) {
            return Ok(Some(row.clone()));
        }
        if depth >= DEPTH_LIMIT || self.cache.len() >= NORMAL_FORM_LIMIT {
            return Ok(None);
        }
        self.run.check()?;
        let g = self
            .rules
            .iter()
            .position(|g| super::sparse::divides(g.leading(), key))
            .expect("staircase contains every standard monomial");
        let mut shift = Vec::new();
        super::sparse::quotient_into(key, self.rules[g].leading(), &mut shift);
        let mut out = vec![Rational::ZERO; self.positions.len()];
        let mut next = vec![0; key.len()];
        for i in 1..self.rules[g].len() {
            super::sparse::product_into(&shift, self.rules[g].row(i), &mut next)?;
            let Some(term) = self.of(&next, depth + 1)? else {
                return Ok(None);
            };
            subtract_multiple(&mut out, &term, &self.rules[g].coefficients[i], self.run)?;
        }
        self.cache.insert(key.to_vec(), out.clone());
        Ok(Some(out))
    }
}
