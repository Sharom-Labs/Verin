//! The truncated series value the engine computes with: dense coefficients
//! of `t^(start/q)`, `t^((start + 1)/q)`, ..., then a remainder
//! `O(t^(order/q) · |log t|^logs)`, in one variable `t` that tends to `0`
//! (`x - a`, `a - x`, or `1/x`; see [`super::point`]).
//!
//! A Taylor series has `q = 1` and `start ≥ 0`, a Laurent series a negative
//! `start`, and a Puiseux series `q > 1`. Log-series keep `log t` inside
//! coefficients (polynomials in it), so `logs` bounds the remainder's log
//! factor. An exact series (a polynomial in `t`, such as the variable
//! itself) has no remainder: `order` is [`EXACT`].

use std::borrow::Cow;

use verin_kernel::{Error, ErrorKind};

use super::coefficient::{Arithmetic, Coefficient};

/// The order of a series with no remainder.
pub(crate) const EXACT: i64 = i64::MAX / 8;

/// The finest grid of exponents, `1/q`, and the longest run of coefficients
/// one sum stores. The storage is dense, so a sparse `1 + x^(10^12)` or
/// `x^(1/10^12) + x` would ask for the memory of every exponent between.
pub(crate) const MAX_GRID: i64 = 1_000_000;

pub(super) fn grid_too_large() -> Error {
    Error::new(
        ErrorKind::PrecisionNotReached,
        "the exponents of this expansion are too large or too far apart",
    )
}

/// The exponent `v·n`, where it stays well below [`EXACT`].
pub(super) fn leading_exponent(v: i64, n: i64) -> Result<i64, Error> {
    v.checked_mul(n)
        .filter(|e| e.unsigned_abs() < EXACT as u64 / 4)
        .ok_or_else(grid_too_large)
}

#[derive(Clone, Debug)]
pub(crate) struct Series {
    /// `q`: exponents are multiples of `1/q`.
    pub(crate) denominator: i64,
    /// The exponent of the first coefficient, in units of `1/q`.
    pub(crate) start: i64,
    pub(crate) coefficients: Vec<Coefficient>,
    /// The remainder's exponent in units of `1/q`, or [`EXACT`].
    pub(crate) order: i64,
    /// The remainder's power of `|log t|`.
    pub(crate) logs: u32,
    /// A bound on the power of `log t` in any coefficient.
    pub(crate) coefficient_logs: u32,
}

/// A strict bound on exponents: a series meets it when its remainder's
/// exponent is greater than `numerator / denominator`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) numerator: i64,
    pub(crate) denominator: i64,
}

pub(crate) fn gcd(a: i64, b: i64) -> i64 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Bound {
    pub(crate) fn new(numerator: i64, denominator: i64) -> Bound {
        let g = gcd(numerator, denominator).max(1);
        let sign = if denominator < 0 { -1 } else { 1 };
        Bound {
            numerator: sign * numerator / g,
            denominator: sign * denominator / g,
        }
    }

    /// The least order in units of `1/q` that meets the bound.
    pub(crate) fn units(self, q: i64) -> i64 {
        (self.numerator * q).div_euclid(self.denominator) + 1
    }

    /// The bound moved by `-exponent` (units of `1/q`): what a factor must
    /// reach when the others contribute `exponent`.
    pub(crate) fn minus(self, units: i64, q: i64) -> Bound {
        Bound::new(
            self.numerator * q - units * self.denominator,
            self.denominator * q,
        )
    }

    /// The bound, raised to reach past the constant term.
    pub(crate) fn at_least_zero(self) -> Bound {
        if self.numerator < 0 {
            Bound::new(0, 1)
        } else {
            self
        }
    }

    pub(crate) fn plus_integer(self, n: i64) -> Bound {
        Bound::new(self.numerator + n * self.denominator, self.denominator)
    }
}

impl Series {
    pub(crate) fn exact(start: i64, denominator: i64, coefficients: Vec<Coefficient>) -> Series {
        Series {
            denominator,
            start,
            coefficients,
            order: EXACT,
            logs: 0,
            coefficient_logs: 0,
        }
        .normalized()
    }

    pub(crate) fn constant(c: Coefficient) -> Series {
        Series::exact(0, 1, vec![c])
    }

    pub(crate) fn is_exact(&self) -> bool {
        self.order >= EXACT
    }

    /// The series with leading zero coefficients removed (the remainder
    /// alone when every known coefficient is zero).
    pub(crate) fn normalized(mut self) -> Series {
        let zeros = self.coefficients.iter().take_while(|c| c.is_zero()).count();
        if zeros > 0 {
            self.coefficients.drain(..zeros);
            self.start += zeros as i64;
        }
        while self.coefficients.last().is_some_and(Coefficient::is_zero) && self.is_exact() {
            self.coefficients.pop();
        }
        if self.coefficients.is_empty() && !self.is_exact() {
            self.start = self.order;
        }
        self
    }

    /// The exponent of the leading term (units of `1/q`), or `None` when
    /// nothing is known below the remainder (or the series is exactly 0).
    pub(crate) fn valuation(&self) -> Option<i64> {
        if self.coefficients.is_empty() {
            None
        } else {
            Some(self.start)
        }
    }

    pub(crate) fn is_zero_exactly(&self) -> bool {
        self.is_exact() && self.coefficients.is_empty()
    }

    /// The coefficient of `t^(index/q)` (zero outside the known range).
    pub(crate) fn at(&self, index: i64) -> Coefficient {
        self.at_ref(index)
            .cloned()
            .unwrap_or_else(Coefficient::zero)
    }

    pub(crate) fn at_ref(&self, index: i64) -> Option<&Coefficient> {
        self.coefficients
            .get(usize::try_from(index - self.start).ok()?)
    }

    /// The same series with exponents in units of `1/(q·factor)`.
    pub(crate) fn ramified(&self, denominator: i64) -> Series {
        if denominator == self.denominator {
            return self.clone();
        }
        let factor = denominator / self.denominator;
        let mut coefficients = Vec::with_capacity(self.coefficients.len() * factor as usize);
        for (i, c) in self.coefficients.iter().enumerate() {
            if i > 0 {
                for _ in 1..factor {
                    coefficients.push(Coefficient::zero());
                }
            }
            coefficients.push(c.clone());
        }
        Series {
            denominator,
            start: self.start * factor,
            coefficients,
            order: if self.is_exact() {
                EXACT
            } else {
                self.order * factor
            },
            logs: self.logs,
            coefficient_logs: self.coefficient_logs,
        }
    }

    /// Both series over a common denominator, borrowing those already
    /// expressed in the needed units.
    fn common<'a>(
        a: &'a Series,
        b: &'a Series,
    ) -> Result<(Cow<'a, Series>, Cow<'a, Series>), Error> {
        if a.denominator == b.denominator {
            return Ok((Cow::Borrowed(a), Cow::Borrowed(b)));
        }
        let q = (a.denominator / gcd(a.denominator, b.denominator))
            .checked_mul(b.denominator)
            .filter(|&q| q <= MAX_GRID)
            .ok_or_else(grid_too_large)?;
        Ok((a.in_units(q), b.in_units(q)))
    }

    fn in_units(&self, denominator: i64) -> Cow<'_, Series> {
        if denominator == self.denominator {
            Cow::Borrowed(self)
        } else {
            Cow::Owned(self.ramified(denominator))
        }
    }

    /// The logarithms a remainder at `order` needs for the coefficient
    /// dropped there.
    fn dropped_logs(&self, order: i64) -> u32 {
        match self.at_ref(order) {
            Some(Coefficient::Symbolic(_)) => self.coefficient_logs,
            _ => 0,
        }
    }

    /// The series with the remainder moved down to `order` (units of
    /// `1/q`), dropping the coefficients at or beyond it. The first one
    /// dropped decides the remainder's logarithms: `log t` is no `O(1)`.
    pub(crate) fn truncated(mut self, order: i64) -> Series {
        if order >= self.order {
            return self;
        }
        self.logs = self.logs.max(self.dropped_logs(order));
        let keep = (order - self.start).max(0) as usize;
        self.coefficients.truncate(keep);
        self.order = order;
        if self.coefficients.is_empty() {
            self.start = order;
        }
        self
    }

    /// The series truncated to just meet `bound`, if it is beyond it.
    pub(crate) fn truncated_to(self, bound: Bound) -> Series {
        let units = bound.units(self.denominator);
        self.truncated(units)
    }

    /// Whether the series is known beyond `bound`.
    pub(crate) fn meets(&self, bound: Bound) -> bool {
        self.order >= bound.units(self.denominator)
    }

    /// `t^(units/q) · self`.
    pub(crate) fn shifted(mut self, units: i64) -> Series {
        self.start += units;
        if !self.is_exact() {
            self.order += units;
        }
        self
    }

    pub(crate) fn add(
        arithmetic: &Arithmetic<'_, '_>,
        a: &Series,
        b: &Series,
    ) -> Result<Series, Error> {
        if a.is_zero_exactly() {
            return Ok(b.clone().normalized());
        }
        let (a, b) = Series::common(a, b)?;
        let order = a.order.min(b.order);
        let start = a.start.min(b.start);
        let end = if order >= EXACT {
            (a.start + a.coefficients.len() as i64).max(b.start + b.coefficients.len() as i64)
        } else {
            order
        };
        if end.saturating_sub(start) > MAX_GRID {
            return Err(grid_too_large());
        }
        let mut coefficients = Vec::with_capacity((end - start).max(0) as usize);
        let zero = Coefficient::zero();
        for index in start..end {
            coefficients.push(arithmetic.add(
                a.at_ref(index).unwrap_or(&zero),
                b.at_ref(index).unwrap_or(&zero),
            )?);
        }
        Ok(Series {
            denominator: a.denominator,
            start: start.min(end),
            coefficients,
            order,
            logs: [a.logs, b.logs, a.dropped_logs(order), b.dropped_logs(order)]
                .into_iter()
                .fold(0, u32::max),
            coefficient_logs: a.coefficient_logs.max(b.coefficient_logs),
        }
        .normalized())
    }

    /// Accumulate a wide sum without copying the dense prefix for every
    /// summand. Leading zeros are kept until the final normalization.
    pub(crate) fn add_into(
        &mut self,
        arithmetic: &Arithmetic<'_, '_>,
        mut other: Series,
    ) -> Result<(), Error> {
        if self.denominator != other.denominator {
            *self = Self::add(arithmetic, self, &other)?;
            return Ok(());
        }
        if self.start > other.start {
            std::mem::swap(self, &mut other);
        }
        self.order = self.order.min(other.order);
        for logs in [
            other.logs,
            self.dropped_logs(self.order),
            other.dropped_logs(self.order),
        ] {
            self.logs = self.logs.max(logs);
        }
        self.coefficient_logs = self.coefficient_logs.max(other.coefficient_logs);
        let mut length = other.coefficients.len();
        if !self.is_exact() {
            let known =
                |start: i64| usize::try_from((self.order - start).max(0)).unwrap_or(usize::MAX);
            self.coefficients.truncate(known(self.start));
            length = length.min(known(other.start));
        }
        if length == 0 {
            return Ok(());
        }
        if other.start - self.start > MAX_GRID {
            return Err(grid_too_large());
        }
        let offset = (other.start - self.start) as usize;
        if self.coefficients.len() < offset + length {
            self.coefficients
                .resize(offset + length, Coefficient::zero());
        }
        for (a, b) in self.coefficients[offset..offset + length]
            .iter_mut()
            .zip(other.coefficients)
        {
            if !b.is_zero() {
                *a = if a.is_zero() {
                    b
                } else {
                    arithmetic.add(a, &b)?
                };
            }
        }
        Ok(())
    }

    pub(crate) fn negate(&self, arithmetic: &Arithmetic<'_, '_>) -> Result<Series, Error> {
        let mut result = self.clone();
        for c in &mut result.coefficients {
            *c = arithmetic.negate(c)?;
        }
        Ok(result)
    }

    pub(crate) fn scale(
        &self,
        arithmetic: &Arithmetic<'_, '_>,
        factor: &Coefficient,
    ) -> Result<Series, Error> {
        if factor.is_zero() {
            return Ok(Series::exact(0, 1, Vec::new()));
        }
        let mut result = self.clone();
        for c in &mut result.coefficients {
            *c = arithmetic.multiply(c, factor)?;
        }
        Ok(result.normalized())
    }

    /// The Cauchy product. Its remainder is the least of each remainder
    /// times the other's leading term.
    pub(crate) fn multiply(
        arithmetic: &Arithmetic<'_, '_>,
        a: &Series,
        b: &Series,
    ) -> Result<Series, Error> {
        let (a, b) = Series::common(a, b)?;
        let q = a.denominator;
        let add_logs = |left: u32, right: u32| {
            left.checked_add(right).ok_or_else(|| {
                Error::new(
                    ErrorKind::PrecisionNotReached,
                    "series product exceeds the logarithmic degree limit",
                )
            })
        };
        let logs = add_logs(a.logs, b.coefficient_logs)?
            .max(add_logs(b.logs, a.coefficient_logs)?)
            .max(add_logs(a.logs, b.logs)?);
        let coefficient_logs = add_logs(a.coefficient_logs, b.coefficient_logs)?;
        let (Some(va), Some(vb)) = (a.valuation(), b.valuation()) else {
            // One factor is a bare remainder (or exactly zero).
            let order = match (a.is_zero_exactly(), b.is_zero_exactly()) {
                (true, _) | (_, true) => EXACT,
                _ => {
                    let lowest = |s: &Series| s.valuation().unwrap_or(s.order);
                    sum_orders(a.order, lowest(&b)).min(sum_orders(b.order, lowest(&a)))
                }
            };
            return Ok(Series {
                denominator: q,
                start: if order >= EXACT { 0 } else { order },
                coefficients: Vec::new(),
                order,
                logs,
                coefficient_logs,
            });
        };
        let order = sum_orders(a.order, vb).min(sum_orders(b.order, va));
        // Two known coefficients may also meet at the remainder's exponent.
        let meets_at_order = || {
            a.coefficients.iter().enumerate().any(|(i, x)| {
                b.at_ref(order - a.start - i as i64)
                    .is_some_and(|y| x.is_symbolic() || y.is_symbolic())
            })
        };
        let logs = if logs < coefficient_logs && order < EXACT && meets_at_order() {
            coefficient_logs
        } else {
            logs
        };
        let start = va + vb;
        let length = if order >= EXACT {
            a.coefficients.len() + b.coefficients.len() - 1
        } else {
            (order - start).max(0) as usize
        };
        if let Some(coefficients) = super::rational_product::multiply(
            arithmetic.ctx,
            &a.coefficients,
            &b.coefficients,
            length,
        )? {
            return Ok(Series {
                denominator: q,
                start,
                coefficients,
                order,
                logs,
                coefficient_logs,
            }
            .normalized());
        }
        // With a single known coefficient in either factor, each output
        // coefficient has at most one contribution. The order above still
        // accounts for the first unknown coefficient of either factor.
        if length >= 48 {
            for (monomial, dense) in [(&a, &b), (&b, &a)] {
                if let [Coefficient::Rational(unit)] = monomial.coefficients.as_slice()
                    && unit.is_integer()
                    && let Some(sign @ (-1 | 1)) = unit.numerator().to_i64()
                {
                    let known = &dense.coefficients[..length.min(dense.coefficients.len())];
                    let coefficients = if sign == 1 {
                        known.to_vec()
                    } else {
                        known
                            .iter()
                            .map(|c| arithmetic.negate(c))
                            .collect::<Result<_, _>>()?
                    };
                    return Ok(Series {
                        denominator: q,
                        start,
                        coefficients,
                        order,
                        logs,
                        coefficient_logs,
                    }
                    .normalized());
                }
            }
        }
        let mut coefficients = Vec::with_capacity(length);
        for k in 0..length {
            let mut terms = Vec::new();
            let low = k.saturating_sub(b.coefficients.len() - 1);
            let high = k.min(a.coefficients.len() - 1);
            for i in low..=high {
                let (x, y) = (&a.coefficients[i], &b.coefficients[k - i]);
                if !x.is_zero() && !y.is_zero() {
                    terms.push(arithmetic.multiply(x, y)?);
                }
            }
            coefficients.push(arithmetic.sum(terms)?);
        }
        Ok(Series {
            denominator: q,
            start,
            coefficients,
            order,
            logs,
            coefficient_logs,
        }
        .normalized())
    }
}

fn sum_orders(order: i64, shift: i64) -> i64 {
    if order >= EXACT { EXACT } else { order + shift }
}
