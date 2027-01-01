//! An independent reader of expansion certificates.
//!
//! It recomputes the function bottom-up in truncated sums of scale
//! monomials: no nested series, no exact coefficients, no search for a
//! scale, and no retries. Every sum `Σ cᵢ·mᵢ + O(m)` it makes is a true
//! statement, by the rules for `O` under sums, products, and the Taylor
//! series of `exp`, `log(1 + v)`, and `(1 + v)^r` at a `v → 0`; so the
//! claimed terms follow where it agrees with them, given that the scale is
//! one, which is checked first. What it can't follow (special functions,
//! terms beyond all orders of another scale) it does not accept.
//!
//! None of this is proved in Lean. Mathlib has `Asymptotics.IsBigO.add`,
//! `.mul`, and `.comp_tendsto` for the arithmetic; `Real.exp_bound`,
//! `Real.hasSum_pow_div_log_of_abs_lt_one`, and the binomial series for the
//! three functions; the order of the monomials
//! is `isLittleO_log_id_atTop` and `isLittleO_pow_exp_atTop` composed with
//! the elements. Missing is the induction over a scale.

use std::cmp::Ordering;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, IdMap, NodeView, Rational};

use super::Certificate;
use super::constants::{self, Zero, whole};
use crate::limit::outcome::{Stop, constant_sign, is_fatal, is_real};
use crate::series::requirements::{Defined, provably_nonzero};

/// Terms kept of a sum, beyond those of the claim.
const EXTRA: usize = 24;
const LARGEST_LENGTH: usize = 60;
const BUDGET: u32 = 400_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// This reader computes the same terms and a remainder at least as small,
    /// under the conditions that the certificate states. No Lean theorem
    /// covers its arithmetic.
    Holds,
    /// The scale is not one, or a term is wrong.
    Fails(&'static str),
    /// Outside what this reader follows.
    NotCovered(&'static str),
}

/// Why reading stops.
enum Halt {
    Verdict(Verdict),
    Error(Error),
}

impl From<Error> for Halt {
    fn from(error: Error) -> Halt {
        Halt::Error(error)
    }
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Halt {
        match stop {
            Stop::Error(error) => Halt::Error(error),
            _ => not_covered("a constant whose sign or vanishing is undecided"),
        }
    }
}

fn not_covered(reason: &'static str) -> Halt {
    Halt::Verdict(Verdict::NotCovered(reason))
}

fn fails(reason: &'static str) -> Halt {
    Halt::Verdict(Verdict::Fails(reason))
}

/// Exponents of all elements, from the fastest to the slowest; the order of
/// these vectors is the order of growth.
type Exponents = Vec<Rational>;

/// `Σ c·m + O(cut)`, the monomials descending.
#[derive(Clone, Debug, Default)]
struct Sum {
    terms: Vec<(Exponents, Expr)>,
    cut: Option<Exponents>,
}

impl Sum {
    fn top(&self) -> Option<&Exponents> {
        self.terms.first().map(|(m, _)| m).or(self.cut.as_ref())
    }
}

struct Reader<'c, 'w> {
    ctx: &'c Ctx<'w>,
    /// From the fastest to the slowest.
    symbols: Vec<Expr>,
    /// The logarithms of the elements, where given.
    logarithms: Vec<Option<Sum>>,
    /// What the certificate's conditions say.
    stated: Defined,
    length: usize,
    spent: u32,
    memo: IdMap<Expr, Sum>,
}

/// Whether reading the certificate's function gives its statement.
pub fn verify(ctx: &Ctx<'_>, certificate: &Certificate) -> Result<Verdict, Error> {
    let mut stated = Defined::default();
    for &condition in &certificate.conditions {
        stated.add_condition(ctx, condition)?;
    }
    let mut reader = Reader {
        ctx,
        symbols: certificate.elements.iter().rev().map(|(s, _)| *s).collect(),
        logarithms: Vec::new(),
        stated,
        length: (certificate.terms.len() + EXTRA).min(LARGEST_LENGTH),
        spent: 0,
        memo: IdMap::default(),
    };
    match reader.verify(certificate) {
        Ok(()) => Ok(Verdict::Holds),
        Err(Halt::Verdict(verdict)) => Ok(verdict),
        Err(Halt::Error(error)) if is_fatal(&error) => Err(error),
        Err(Halt::Error(_)) => Ok(Verdict::NotCovered("a step that can't be computed")),
    }
}

impl Reader<'_, '_> {
    fn charge(&mut self, units: usize) -> Result<(), Halt> {
        self.ctx.check().map_err(Error::from)?;
        self.spent = self.spent.saturating_add(units as u32);
        if self.spent > BUDGET {
            return Err(not_covered("the work limit of the check is reached"));
        }
        Ok(())
    }

    fn one(&self) -> Exponents {
        vec![Rational::ZERO; self.symbols.len()]
    }

    fn constant(&self, c: Expr) -> Result<Sum, Halt> {
        Ok(Sum {
            terms: if constants::zero(self.ctx, c)? == Zero::Yes {
                Vec::new()
            } else {
                vec![(self.one(), c)]
            },
            cut: None,
        })
    }

    /// A parameter's domain must be stated: arithmetic may cancel it.
    fn defined(&self, e: Expr) -> Result<(), Halt> {
        let mut needed = Defined::default();
        needed.add_value(self.ctx, e)?;
        for &u in needed.nonzero() {
            if !provably_nonzero(self.ctx, u)? && !self.stated.is_nonzero(self.ctx, u)? {
                return Err(not_covered("a parameter whose domain is not stated"));
            }
        }
        Ok(())
    }

    fn monomial(&self, exponents: &[(Expr, Rational)]) -> Result<Exponents, Halt> {
        let mut result = self.one();
        for (symbol, exponent) in exponents {
            let Some(position) = self.symbols.iter().position(|s| s == symbol) else {
                return Err(fails("a monomial in a function that is not in the scale"));
            };
            result[position] = exponent.clone();
        }
        Ok(result)
    }

    fn add_exponents(&self, a: &Exponents, b: &Exponents) -> Result<Exponents, Halt> {
        a.iter()
            .zip(b)
            .map(|(x, y)| {
                x.add(y, self.ctx.run())
                    .map_err(|interrupt| Halt::Error(Error::from(interrupt)))
            })
            .collect()
    }

    fn scale_exponents(&self, a: &Exponents, factor: &Rational) -> Result<Exponents, Halt> {
        a.iter()
            .map(|x| {
                x.multiply(factor, self.ctx.run())
                    .map_err(|interrupt| Halt::Error(Error::from(interrupt)))
            })
            .collect()
    }

    /// Joins like monomials and keeps at most `length` terms.
    fn normalized(
        &mut self,
        mut terms: Vec<(Exponents, Expr)>,
        mut cut: Option<Exponents>,
    ) -> Result<Sum, Halt> {
        self.charge(terms.len())?;
        terms.sort_by(|a, b| b.0.cmp(&a.0));
        let mut joined: Vec<(Exponents, Expr)> = Vec::new();
        let mut index = 0;
        while index < terms.len() {
            let monomial = terms[index].0.clone();
            if cut.as_ref().is_some_and(|cut| monomial <= *cut) {
                break;
            }
            let mut same = Vec::new();
            while index < terms.len() && terms[index].0 == monomial {
                same.push(terms[index].1);
                index += 1;
            }
            let sum = constants::add(self.ctx, &same)?;
            if constants::zero(self.ctx, sum)? == Zero::Yes {
                continue;
            }
            if joined.len() == self.length {
                cut = Some(monomial);
                break;
            }
            joined.push((monomial, constants::unguarded(self.ctx, sum)?));
        }
        Ok(Sum { terms: joined, cut })
    }

    fn sum(&mut self, parts: &[Sum]) -> Result<Sum, Halt> {
        let terms = parts.iter().flat_map(|p| p.terms.iter().cloned()).collect();
        let cut = parts.iter().filter_map(|p| p.cut.clone()).max();
        self.normalized(terms, cut)
    }

    fn product(&mut self, a: &Sum, b: &Sum) -> Result<Sum, Halt> {
        self.product_above(a, b, None)
    }

    /// The product, where terms up to `floor` are not needed.
    fn product_above(&mut self, a: &Sum, b: &Sum, floor: Option<&Exponents>) -> Result<Sum, Halt> {
        let (Some(top_a), Some(top_b)) = (a.top(), b.top()) else {
            return Ok(Sum::default());
        };
        self.charge(a.terms.len())?;
        let mut cuts = Vec::from_iter(floor.cloned());
        if let Some(cut) = &a.cut {
            cuts.push(self.add_exponents(cut, top_b)?);
        }
        if let Some(cut) = &b.cut {
            cuts.push(self.add_exponents(cut, top_a)?);
        }
        let cut = cuts.into_iter().max();
        let mut terms = Vec::new();
        for (ma, ca) in &a.terms {
            for (mb, cb) in &b.terms {
                let monomial = self.add_exponents(ma, mb)?;
                // The next ones are smaller still.
                if cut.as_ref().is_some_and(|cut| monomial <= *cut) {
                    break;
                }
                self.charge(1)?;
                terms.push((monomial, self.ctx.multiply(*ca, *cb)?));
            }
        }
        self.normalized(terms, cut)
    }

    fn times(&mut self, a: &Sum, monomial: &Exponents, c: Expr) -> Result<Sum, Halt> {
        let factor = Sum {
            terms: vec![(monomial.clone(), c)],
            cut: None,
        };
        self.product(a, &factor)
    }

    /// `Σ tₙ·vⁿ` for `v → 0`, from `tₙ/tₙ₋₁`.
    fn series(
        &mut self,
        v: &Sum,
        first: Rational,
        second: Rational,
        ratio: impl Fn(i64) -> Result<Rational, Error>,
    ) -> Result<Sum, Halt> {
        let ctx = self.ctx;
        let one = self.one();
        let mut parts = vec![self.constant(ctx.rational(first)?)?];
        let Some(top) = v.top().cloned() else {
            return self.sum(&parts);
        };
        if top.cmp(&one) != Ordering::Less {
            return Err(not_covered("a remainder that does not tend to zero"));
        }
        let mut coefficient = second;
        let mut power = v.clone();
        for n in 1..=self.length as i64 {
            let c = ctx.rational(coefficient.clone())?;
            let part = self.times(&power, &one, c)?;
            parts.push(part);
            coefficient = coefficient
                .multiply(&ratio(n + 1)?, ctx.run())
                .map_err(Error::from)?;
            if coefficient.is_zero() {
                return self.sum(&parts);
            }
            // The remainder of `v` is one of the sum, too.
            power = self.product_above(&power, v, v.cut.as_ref())?;
            if power.top().is_none() {
                return self.sum(&parts);
            }
            if power.terms.is_empty() {
                break;
            }
        }
        // The powers left out are O of the next one.
        parts.push(Sum {
            terms: Vec::new(),
            cut: power.top().cloned(),
        });
        self.sum(&parts)
    }

    /// `c·m·(1 + v)`, with `c ≠ 0`.
    fn factored(&mut self, a: &Sum) -> Result<(Expr, Exponents, Sum), Halt> {
        let Some((monomial, c)) = a.terms.first().cloned() else {
            return Err(not_covered("a leading term beyond the terms that are kept"));
        };
        match constants::zero(self.ctx, c)? {
            Zero::Unknown => {
                return Err(not_covered("a leading coefficient that is undecided"));
            }
            Zero::Where if !self.stated.is_nonzero(self.ctx, c)? => {
                return Err(not_covered(
                    "a leading coefficient that may vanish, without a stated condition",
                ));
            }
            _ => {}
        }
        let rest = Sum {
            terms: a.terms[1..].to_vec(),
            cut: a.cut.clone(),
        };
        let inverse = constants::reciprocal(self.ctx, c)?;
        let down = self.scale_exponents(&monomial, &whole(-1))?;
        let v = self.times(&rest, &down, constants::unguarded(self.ctx, inverse)?)?;
        Ok((c, monomial, v))
    }

    fn read(&mut self, e: Expr) -> Result<Sum, Halt> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(known.clone());
        }
        self.charge(1)?;
        let sum = self.read_new(e)?;
        self.memo.insert(e, sum.clone());
        Ok(sum)
    }

    fn read_new(&mut self, e: Expr) -> Result<Sum, Halt> {
        let ctx = self.ctx;
        if let Some(position) = self.symbols.iter().position(|s| *s == e) {
            let mut exponents = self.one();
            exponents[position] = Rational::ONE;
            return Ok(Sum {
                terms: vec![(exponents, constants::integer(ctx, 1)?)],
                cut: None,
            });
        }
        let mut varies = false;
        for &symbol in &self.symbols {
            varies |= ctx.has_free_symbol(e, symbol)?;
        }
        if !varies {
            self.defined(e)?;
            return self.constant(e);
        }
        let (function, arguments) = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => (function, arguments),
            _ => return Err(not_covered("a kind of value that is not read")),
        };
        let is = |builtin: F| function == builtin.id();
        if is(F::Power) && constants::rational_value(ctx, arguments[1])?.is_none() {
            let base = self.read(arguments[0])?;
            let exponent = self.read(arguments[1])?;
            let log = self.logarithm(&base)?;
            let product = self.product(&exponent, &log)?;
            return self.exponential(product);
        }
        if is(F::Add) || is(F::Multiply) {
            let mut parts = Vec::with_capacity(arguments.len());
            for &argument in arguments {
                parts.push(self.read(argument)?);
            }
            if is(F::Add) {
                return self.sum(&parts);
            }
            let mut product = self.constant(constants::integer(ctx, 1)?)?;
            for part in &parts {
                product = self.product(&product, part)?;
            }
            return Ok(product);
        }
        let first = match arguments {
            [first] | [first, _] => self.read(*first)?,
            _ => return Err(not_covered("a function that is not read")),
        };
        if is(F::Exp) {
            return self.exponential(first);
        }
        if is(F::Log) {
            return self.logarithm(&first);
        }
        let exponent = if is(F::Sqrt) {
            constants::ratio(1, 2)?
        } else if is(F::Power)
            && let Some(exponent) = constants::rational_value(ctx, arguments[1])?
        {
            exponent
        } else {
            return Err(not_covered("a special function"));
        };
        let (c, monomial, v) = self.factored(&first)?;
        if !exponent.is_integer() && constant_sign(ctx, c)? != 1 {
            return Err(not_covered("a fractional power of a negative value"));
        }
        let run = ctx.run();
        let power = self.series(&v, Rational::ONE, exponent.clone(), |n| {
            // C(r, n)/C(r, n-1) = (r - n + 1)/n
            Ok(exponent
                .subtract(&whole(n - 1), run)?
                .divide(&whole(n), run)?)
        })?;
        let monomial = self.scale_exponents(&monomial, &exponent)?;
        let c = constants::unguarded(ctx, constants::power(ctx, c, &exponent)?)?;
        self.times(&power, &monomial, c)
    }

    fn logarithm(&mut self, a: &Sum) -> Result<Sum, Halt> {
        let ctx = self.ctx;
        let (c, monomial, v) = self.factored(a)?;
        if constant_sign(ctx, c)? != 1 {
            return Err(not_covered("the logarithm of a negative value"));
        }
        let run = ctx.run();
        let mut parts = vec![
            self.constant(constants::logarithm(ctx, c)?)?,
            // tₙ/tₙ₋₁ = -(n - 1)/n
            self.series(&v, Rational::ZERO, Rational::ONE, |n| {
                Ok(whole(1 - n).divide(&whole(n), run)?)
            })?,
        ];
        for (position, exponent) in monomial.iter().enumerate() {
            if exponent.is_zero() {
                continue;
            }
            let Some(log) = self.logarithms.get(position).cloned().flatten() else {
                return Err(not_covered("the logarithm of the slowest element"));
            };
            let one = self.one();
            let exponent = ctx.rational(exponent.clone())?;
            parts.push(self.times(&log, &one, exponent)?);
        }
        self.sum(&parts)
    }

    fn exponential(&mut self, mut a: Sum) -> Result<Sum, Halt> {
        let ctx = self.ctx;
        let run = ctx.run();
        let one = self.one();
        if a.cut.as_ref().is_some_and(|cut| *cut >= one) {
            return Err(not_covered(
                "an exponent known only up to a large remainder",
            ));
        }
        let mut exponents = self.one();
        // Each step removes the leading term, and adds only smaller ones.
        for _ in 0..4 * self.length {
            let Some((monomial, c)) = a.terms.first().cloned() else {
                break;
            };
            if monomial <= one {
                break;
            }
            if !is_real(ctx, c)? {
                return Err(not_covered("an exponent that is not real"));
            }
            let found = self
                .logarithms
                .iter()
                .enumerate()
                .find_map(|(position, log)| {
                    let log = log.as_ref()?;
                    let (leading, coefficient) = log.terms.first()?;
                    (*leading == monomial).then(|| (position, *coefficient, log.clone()))
                });
            let Some((position, coefficient, log)) = found else {
                return Err(not_covered("an exponential that is not in the scale"));
            };
            let quotient = ctx.multiply(c, constants::reciprocal(ctx, coefficient)?)?;
            let quotient = constants::unguarded(ctx, quotient)?;
            let Some(ratio) = constants::rational_value(ctx, quotient)? else {
                return Err(not_covered("exponents without a rational ratio"));
            };
            exponents[position] = exponents[position].add(&ratio, run).map_err(Error::from)?;
            let negative = ctx.rational(ratio.negate())?;
            let removed = self.times(&log, &one, negative)?;
            a = self.sum(&[a, removed])?;
        }
        let mut constant = None;
        let mut small = Sum {
            terms: Vec::new(),
            cut: a.cut.clone(),
        };
        for (monomial, c) in a.terms {
            match monomial.cmp(&one) {
                Ordering::Greater => {
                    return Err(not_covered("an exponential with too many parts"));
                }
                Ordering::Equal => constant = Some(c),
                Ordering::Less => small.terms.push((monomial, c)),
            }
        }
        let series = self.series(&small, Rational::ONE, Rational::ONE, |n| {
            Ok(whole(n).reciprocal()?)
        })?;
        let factor = match constant {
            Some(c) => constants::unguarded(ctx, constants::exponential(ctx, c)?)?,
            None => constants::integer(ctx, 1)?,
        };
        self.times(&series, &exponents, factor)
    }

    /// The elements tend to infinity, each faster than every power of the
    /// one before: their logarithms do, and have strictly increasing orders.
    fn check_scale(&mut self, certificate: &Certificate) -> Result<(), Halt> {
        let count = certificate.elements.len();
        self.logarithms = vec![None; count];
        let one = self.one();
        let mut previous: Option<Exponents> = None;
        for (index, (_, log)) in certificate.elements.iter().enumerate() {
            let position = count - 1 - index;
            let Some(log) = log else {
                if index == 0 {
                    // The slowest: an iterated logarithm of the variable.
                    continue;
                }
                return Err(not_covered("an element without a finite logarithm"));
            };
            // Read with the elements before it only.
            for (later, _) in &certificate.elements[index..] {
                if self.ctx.has_free_symbol(*log, *later)? {
                    return Err(fails("an element defined by itself or a faster one"));
                }
            }
            let sum = self.read(*log)?;
            if sum.cut.is_some() {
                return Err(not_covered("an element without a finite logarithm"));
            }
            let Some((monomial, c)) = sum.terms.first() else {
                return Err(fails("an element that is constant"));
            };
            if *monomial <= one || constant_sign(self.ctx, *c)? != 1 {
                return Err(fails("an element that does not tend to infinity"));
            }
            if previous.as_ref().is_some_and(|known| known >= monomial) {
                return Err(fails("two elements that are not in order"));
            }
            previous = Some(monomial.clone());
            self.logarithms[position] = Some(sum);
        }
        // The chain below the variable: log y, log log y, … are elements.
        let mut symbol = certificate.variable;
        for _ in 0..count {
            let Some((_, log)) = certificate.elements.iter().find(|(s, _)| *s == symbol) else {
                return Err(fails("the variable's logarithms are not in the scale"));
            };
            match log {
                None => return Ok(()),
                Some(log) => symbol = *log,
            }
        }
        Err(fails("the variable's logarithms do not end"))
    }

    fn verify(&mut self, certificate: &Certificate) -> Result<(), Halt> {
        self.check_scale(certificate)?;
        let found = self.read(certificate.function)?;
        let mut claimed = Vec::with_capacity(certificate.terms.len());
        for (c, monomial) in &certificate.terms {
            claimed.push((self.monomial(monomial)?, *c));
        }
        if claimed.windows(2).any(|pair| pair[0].0 <= pair[1].0) {
            return Err(fails("the terms are not in order"));
        }
        let remainder = match &certificate.remainder {
            Some(monomial) => Some(self.monomial(monomial)?),
            None => None,
        };
        // Everything above the remainder must be known, and agree.
        // `o(m)` with the last term's `m` is proved by a smaller `O`.
        let strict = certificate.smaller_than_last;
        let known = match (&found.cut, &remainder) {
            (None, _) => true,
            (Some(cut), Some(remainder)) => cut < remainder || (!strict && cut == remainder),
            (Some(_), None) => false,
        };
        if !known {
            return Err(not_covered("terms beyond those the check computes"));
        }
        let above = |monomial: &Exponents| {
            remainder
                .as_ref()
                .is_none_or(|remainder| monomial > remainder || (strict && monomial == remainder))
        };
        let mut difference: Vec<(Exponents, Expr)> = found
            .terms
            .iter()
            .filter(|(monomial, _)| above(monomial))
            .cloned()
            .collect();
        for (monomial, c) in claimed {
            if !above(&monomial) {
                return Err(fails("a term that the remainder covers"));
            }
            difference.push((monomial, constants::negate(self.ctx, c)?));
        }
        difference.sort_by(|a, b| b.0.cmp(&a.0));
        let mut index = 0;
        while index < difference.len() {
            let monomial = difference[index].0.clone();
            let mut same = Vec::new();
            while index < difference.len() && difference[index].0 == monomial {
                same.push(difference[index].1);
                index += 1;
            }
            let sum = constants::add(self.ctx, &same)?;
            match constants::zero(self.ctx, sum)? {
                Zero::Yes => {}
                Zero::No | Zero::Where => return Err(fails("a coefficient is wrong")),
                Zero::Unknown => return Err(not_covered("two constants not proved equal")),
            }
        }
        Ok(())
    }
}
