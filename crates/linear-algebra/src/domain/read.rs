//! Reading matrix entries into the entry domain: polynomials in the
//! entries' symbols and opaque generators with Gaussian rational
//! coefficients. Numbers, symbols, `ⅈ`, sums, products, and natural powers
//! are read as such; calls of other functions (`sin(q(t))`) and
//! applications (`q(t)`, `f′(t)`) are generators, read as variables.
//! Anything else (roots and other non-integer powers, negative powers)
//! leaves the matrix to the expression path.
//!
//! Zero tests in the domain decide polynomial identity in the variables:
//! a zero polynomial is zero for every value of its generators, so a
//! determinant found zero is zero. Relations between generators
//! (`sin² + cos² = 1`) are not used, as on the expression path, whose
//! `expand` does not use them either.

use std::collections::{BTreeMap, btree_map::Entry};

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, Integer, NodeView, Rational};

/// Exponents (indexed by variable, trailing zeros trimmed) to a Gaussian
/// rational coefficient `(re, im)`, nonzero.
pub(crate) type Terms = BTreeMap<Vec<u32>, (Rational, Rational)>;

/// The variables found so far and the `ⅈ` expression, if seen.
pub(crate) struct Reader<'c, 'w> {
    pub(crate) ctx: &'c Ctx<'w>,
    pub(crate) variables: Vec<Expr>,
    pub(crate) imaginary: Option<Expr>,
}

/// Exponents above this make the matrix use the expression path.
const DEGREE_LIMIT: u64 = 64;

fn trimmed(mut exponents: Vec<u32>) -> Vec<u32> {
    while exponents.last() == Some(&0) {
        exponents.pop();
    }
    exponents
}

fn constant(re: Rational, im: Rational) -> Terms {
    let mut terms = Terms::new();
    if !re.is_zero() || !im.is_zero() {
        terms.insert(Vec::new(), (re, im));
    }
    terms
}

impl Reader<'_, '_> {
    /// `e` as terms, or `None` if it is not a polynomial the domain reads.
    pub(crate) fn read(&mut self, e: Expr) -> Result<Option<Terms>, Error> {
        let ctx = self.ctx;
        Ok(match ctx.view(e)? {
            NodeView::Integer(value) => Some(constant(
                Rational::from_integer(value.clone()),
                Rational::ZERO,
            )),
            NodeView::Rational(value) => Some(constant(value.clone(), Rational::ZERO)),
            NodeView::Symbol(_) | NodeView::Apply { .. } => self.generator(e)?,
            NodeView::Call {
                function,
                arguments,
            } => {
                if function == BuiltinFunction::Add.id() {
                    self.read_sum(arguments)?
                } else if function == BuiltinFunction::Multiply.id() {
                    self.read_product(arguments)?
                } else if function == BuiltinFunction::Power.id() {
                    match arguments {
                        &[base, exponent] => self.read_power(e, base, exponent)?,
                        _ => None,
                    }
                } else {
                    self.generator(e)?
                }
            }
            _ => None,
        })
    }

    /// A matrix entry: a Cartesian number `a + b·ⅈ` (or `b·ⅈ`) directly,
    /// without the separate term maps of its parts; anything else by
    /// [`Reader::read`].
    pub(crate) fn read_entry(&mut self, e: Expr) -> Result<Option<Terms>, Error> {
        if let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(e)?
        {
            if function == BuiltinFunction::Add.id() {
                if let Some(number) = self.cartesian_sum(arguments)? {
                    return Ok(Some(number));
                }
            } else if function == BuiltinFunction::Multiply.id()
                && let Some((value, unit)) = self.imaginary_product(arguments)?
            {
                self.imaginary.get_or_insert(unit);
                return Ok(Some(constant(Rational::ZERO, value)));
            }
        }
        self.read(e)
    }

    /// Read a canonical two-term Cartesian number without making sparse
    /// maps for the separate coefficients. Other forms use the ordinary
    /// polynomial reader.
    fn cartesian_sum(&mut self, arguments: &[Expr]) -> Result<Option<Terms>, Error> {
        let &[a, b] = arguments else { return Ok(None) };
        let (real, imaginary) = if let Some(value) = rational_leaf(self.ctx, a)? {
            (value, b)
        } else if let Some(value) = rational_leaf(self.ctx, b)? {
            (value, a)
        } else {
            return Ok(None);
        };
        let pair = match self.ctx.view(imaginary)? {
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Power.id() => match arguments {
                &[base, exponent] if is_imaginary_unit(self.ctx, base, exponent)? => {
                    Some((Rational::ONE, imaginary))
                }
                _ => None,
            },
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => self.imaginary_product(arguments)?,
            _ => None,
        };
        Ok(pair.map(|(im, unit)| {
            self.imaginary.get_or_insert(unit);
            constant(real, im)
        }))
    }

    fn imaginary_product(&self, arguments: &[Expr]) -> Result<Option<(Rational, Expr)>, Error> {
        let &[a, b] = arguments else { return Ok(None) };
        let (coefficient, unit) = if let Some(value) = rational_leaf(self.ctx, a)? {
            (value, b)
        } else if let Some(value) = rational_leaf(self.ctx, b)? {
            (value, a)
        } else {
            return Ok(None);
        };
        if let NodeView::Call {
            function,
            arguments: &[base, exponent],
        } = self.ctx.view(unit)?
            && function == BuiltinFunction::Power.id()
            && is_imaginary_unit(self.ctx, base, exponent)?
        {
            return Ok(Some((coefficient, unit)));
        }
        Ok(None)
    }

    /// `e` as one variable: a symbol, or an opaque generator (a call of a
    /// function other than `+`, `·`, and powers, or an application such
    /// as `q(t)` or `f′(t)`). Generators are independent indeterminates:
    /// every identity the domain computes holds after substituting their
    /// values, so results stay correct; only relations between them (such
    /// as `sin² + cos² = 1`) go unused, as on the expression path.
    /// A generator that may be infinite (`∞`, a symbol in `ExtendedReals`)
    /// is not read: ring laws fail there (`x - x` is not 0 at `x = ∞`).
    fn generator(&mut self, e: Expr) -> Result<Option<Terms>, Error> {
        if self.ctx.may_be_infinite(e)? {
            return Ok(None);
        }
        let index = match self.variables.iter().position(|&known| known == e) {
            Some(index) => index,
            None => {
                self.variables.push(e);
                self.variables.len() - 1
            }
        };
        let mut exponents = vec![0; index + 1];
        exponents[index] = 1;
        let mut terms = Terms::new();
        terms.insert(exponents, (Rational::ONE, Rational::ZERO));
        Ok(Some(terms))
    }

    fn read_sum(&mut self, arguments: &[Expr]) -> Result<Option<Terms>, Error> {
        // Keep the first term map rather than copying it into an empty sum.
        let Some((&first, rest)) = arguments.split_first() else {
            return Ok(Some(Terms::new()));
        };
        let Some(mut total) = self.read(first)? else {
            return Ok(None);
        };
        for &argument in rest {
            let Some(terms) = self.read(argument)? else {
                return Ok(None);
            };
            for (i, (exponents, (re, im))) in terms.into_iter().enumerate() {
                if i & 255 == 255 {
                    self.ctx.check()?;
                }
                insert(&mut total, exponents, re, im, self.ctx)?;
            }
        }
        Ok(Some(total))
    }

    fn read_product(&mut self, arguments: &[Expr]) -> Result<Option<Terms>, Error> {
        // Keep the first factor rather than multiplying it by a fresh 1.
        let Some((&first, rest)) = arguments.split_first() else {
            return Ok(Some(constant(Rational::ONE, Rational::ZERO)));
        };
        let Some(mut total) = self.read(first)? else {
            return Ok(None);
        };
        for &argument in rest {
            let Some(terms) = self.read(argument)? else {
                return Ok(None);
            };
            total = multiply(&total, &terms, self.ctx)?;
        }
        Ok(Some(total))
    }

    fn read_power(&mut self, e: Expr, base: Expr, exponent: Expr) -> Result<Option<Terms>, Error> {
        let ctx = self.ctx;
        if is_imaginary_unit(ctx, base, exponent)? {
            if self.imaginary.is_none() {
                self.imaginary = Some(e);
            }
            return Ok(Some(constant(Rational::ZERO, Rational::ONE)));
        }
        let NodeView::Integer(power) = ctx.view(exponent)? else {
            return Ok(None);
        };
        let Some(power) = power
            .to_i64()
            .filter(|&p| p >= 0 && (p as u64) <= DEGREE_LIMIT)
        else {
            return Ok(None);
        };
        let Some(terms) = self.read(base)? else {
            return Ok(None);
        };
        let mut total = constant(Rational::ONE, Rational::ZERO);
        for _ in 0..power {
            total = multiply(&total, &terms, ctx)?;
        }
        Ok(Some(total))
    }
}

fn rational_leaf(ctx: &Ctx<'_>, e: Expr) -> Result<Option<Rational>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Some(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

/// `(-1)^(1/2)`.
fn is_imaginary_unit(ctx: &Ctx<'_>, base: Expr, exponent: Expr) -> Result<bool, Error> {
    let half = matches!(ctx.view(exponent)?, NodeView::Rational(q)
        if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2));
    Ok(half && matches!(ctx.view(base)?, NodeView::Integer(n) if n.to_i64() == Some(-1)))
}

/// Adds `re + im·ⅈ` times the monomial to `total`.
fn insert(
    total: &mut Terms,
    exponents: Vec<u32>,
    re: Rational,
    im: Rational,
    ctx: &Ctx<'_>,
) -> Result<(), Error> {
    let run = ctx.run();
    match total.entry(exponents) {
        Entry::Occupied(mut entry) => {
            let (a, b) = entry.get();
            let value = (a.add(&re, run)?, b.add(&im, run)?);
            if value.0.is_zero() && value.1.is_zero() {
                entry.remove();
            } else {
                *entry.get_mut() = value;
            }
        }
        Entry::Vacant(entry) => {
            if !re.is_zero() || !im.is_zero() {
                entry.insert((re, im));
            }
        }
    }
    Ok(())
}

fn multiply(left: &Terms, right: &Terms, ctx: &Ctx<'_>) -> Result<Terms, Error> {
    let run = ctx.run();
    let mut total = Terms::new();
    let mut pairs = 0u8;
    for (left_exponents, (a, b)) in left {
        for (right_exponents, (c, d)) in right {
            // Small rational products do not poll the run on their own.
            pairs = pairs.wrapping_add(1);
            if pairs == 0 {
                ctx.check()?;
            }
            let length = left_exponents.len().max(right_exponents.len());
            let mut exponents = vec![0u32; length];
            for (index, slot) in exponents.iter_mut().enumerate() {
                let sum = u64::from(left_exponents.get(index).copied().unwrap_or(0))
                    + u64::from(right_exponents.get(index).copied().unwrap_or(0));
                *slot = u32::try_from(sum).unwrap_or(u32::MAX);
            }
            let (re, im) = match (b.is_zero(), d.is_zero()) {
                (true, true) => (a.multiply(c, run)?, Rational::ZERO),
                (true, false) => (a.multiply(c, run)?, a.multiply(d, run)?),
                (false, true) => (a.multiply(c, run)?, b.multiply(c, run)?),
                (false, false) => (
                    a.multiply(c, run)?.subtract(&b.multiply(d, run)?, run)?,
                    a.multiply(d, run)?.add(&b.multiply(c, run)?, run)?,
                ),
            };
            insert(&mut total, trimmed(exponents), re, im, ctx)?;
        }
    }
    Ok(total)
}

/// Includes this entry's coefficient denominators in the row or matrix LCM.
pub(crate) fn include_denominators(
    lcm: &mut Integer,
    terms: &Terms,
    ctx: &Ctx<'_>,
) -> Result<(), Error> {
    for (re, im) in terms.values() {
        for part in [re, im] {
            let denominator = part.denominator();
            if denominator != &Integer::ONE {
                *lcm = lcm_of(lcm, denominator, ctx)?;
            }
        }
    }
    Ok(())
}

fn lcm_of(a: &Integer, b: &Integer, ctx: &Ctx<'_>) -> Result<Integer, Error> {
    let run = ctx.run();
    if a == &Integer::ONE {
        return Ok(b.clone());
    }
    if a == b {
        return Ok(a.clone());
    }
    if let (Some(x), Some(y)) = (a.to_i64(), b.to_i64())
        && (x as u64).is_power_of_two()
        && (y as u64).is_power_of_two()
    {
        return Ok(Integer::from_i64(x.max(y)));
    }
    let common = a.gcd(b, run)?;
    let (part, _) = b.divide_floor(&common, run)?;
    Ok(a.multiply(&part, run)?)
}
