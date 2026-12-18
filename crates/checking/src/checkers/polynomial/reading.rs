//! Reading expressions as ratios of reference polynomials over the
//! Gaussian rationals. Everything but numbers, `I` (`(-1)^(1/2)`), sums,
//! products, and integer powers is an opaque atom, keyed by its canonical
//! handle.

use cedar_arithmetic::Rational;
use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, IdMap, IdSet, NodeView};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;

/// The atoms of some expressions, in first-seen order.
pub(crate) struct Atoms {
    pub list: Vec<Expr>,
    index: IdMap<Expr, usize>,
}

/// `numerator / denominator`, defined where every `nonzero` polynomial and
/// the denominator are nonzero.
#[derive(Clone, Debug)]
pub(crate) struct Reading {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
    pub nonzero: Vec<Polynomial>,
}

const MAXIMUM_EXPONENT: u64 = 4096;

impl Atoms {
    /// Whether all atoms are independent symbols, so a nonzero polynomial
    /// in them cannot vanish identically.
    pub(crate) fn only_symbols(&self, ctx: &Ctx<'_>) -> Result<bool, Error> {
        for &atom in &self.list {
            if !matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn of(ctx: &Ctx<'_>, roots: &[Expr]) -> Result<Atoms, Error> {
        let mut atoms = Atoms {
            list: Vec::new(),
            index: IdMap::default(),
        };
        let mut seen = IdSet::default();
        let mut pending = roots.to_vec();
        while let Some(e) = pending.pop() {
            if !seen.insert(e) {
                continue;
            }
            match ctx.view(e)? {
                NodeView::Integer(_) | NodeView::Rational(_) => {}
                NodeView::Call {
                    function,
                    arguments,
                } if is_arithmetic(function) => {
                    if function == BuiltinFunction::Power.id()
                        && integer_exponent(ctx, arguments)?.is_none()
                    {
                        if !is_imaginary_unit(ctx, arguments)? {
                            atoms.insert(e);
                        }
                    } else if function == BuiltinFunction::Power.id() {
                        pending.push(arguments[0]);
                    } else {
                        pending.extend_from_slice(arguments);
                    }
                }
                _ => atoms.insert(e),
            }
        }
        Ok(atoms)
    }

    fn insert(&mut self, e: Expr) {
        if !self.index.contains_key(&e) {
            self.index.insert(e, self.list.len());
            self.list.push(e);
        }
    }

    /// `e` as a fraction, or `None` when it is too large to read here or
    /// has an atom these atoms lack.
    pub(crate) fn read(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Reading>, Error> {
        let width = self.list.len();
        let one = || Polynomial::constant(width, Gaussian::ONE);
        let whole = |numerator| Reading {
            numerator,
            denominator: one(),
            nonzero: Vec::new(),
        };
        Ok(match ctx.view(e)? {
            NodeView::Integer(value) => Some(whole(Polynomial::constant(
                width,
                Gaussian::real(Rational::from_integer(value.clone())),
            ))),
            NodeView::Rational(value) => Some(whole(Polynomial::constant(
                width,
                Gaussian::real(value.clone()),
            ))),
            NodeView::Call {
                function,
                arguments,
            } if is_arithmetic(function) => {
                if function == BuiltinFunction::Power.id() {
                    match integer_exponent(ctx, arguments)? {
                        Some(power) => self.read_power(ctx, arguments[0], power)?,
                        None if is_imaginary_unit(ctx, arguments)? => {
                            Some(whole(Polynomial::constant(width, Gaussian::UNIT)))
                        }
                        None => self.atom(e).map(whole),
                    }
                } else {
                    let adding = function == BuiltinFunction::Add.id();
                    let mut total = Some(whole(Polynomial::constant(
                        width,
                        if adding {
                            Gaussian::ZERO
                        } else {
                            Gaussian::ONE
                        },
                    )));
                    for &argument in arguments {
                        let (Some(left), Some(right)) = (total, self.read(ctx, argument)?) else {
                            return Ok(None);
                        };
                        total = if adding {
                            add(ctx, &left, &right)?
                        } else {
                            multiply(ctx, &left, &right)?
                        };
                    }
                    total
                }
            }
            _ => self.atom(e).map(whole),
        })
    }

    /// Whether an atom other than `variable` itself mentions `variable`:
    /// `x^5000` (too large to read), `sin(x)`, `f(x)`. Such an atom is
    /// not independent of `variable`, so a reading in `variable` must not
    /// treat it as a coefficient (B8 in docs/design/checker-extraction.md).
    pub(crate) fn hides(&self, ctx: &Ctx<'_>, variable: Expr) -> Result<bool, Error> {
        for &atom in &self.list {
            // A symbol mentions only itself.
            if atom == variable || matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                continue;
            }
            if mentions(ctx, atom, variable)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether an atom with a domain of its own (`log(y)`, not a symbol)
    /// occurs in `e` but cancels out of its reading `read`: `e` is then
    /// undefined where that atom is, which the polynomial no longer shows
    /// (B11 in docs/design/checker-extraction.md).
    fn cancels_atom(&self, ctx: &Ctx<'_>, e: Expr, read: &Polynomial) -> Result<bool, Error> {
        let mut only_symbols = true;
        for &atom in &self.list {
            only_symbols &= matches!(ctx.view(atom)?, NodeView::Symbol(_));
        }
        if only_symbols {
            return Ok(false);
        }
        for &atom in &Atoms::of(ctx, &[e])?.list {
            if matches!(ctx.view(atom)?, NodeView::Symbol(_)) {
                continue;
            }
            let survives = self
                .index_of(atom)
                .and_then(|index| read.degree_in(index))
                .is_some_and(|degree| degree > 0);
            if !survives {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The index of atom `e`, if it is one.
    pub(crate) fn index_of(&self, e: Expr) -> Option<usize> {
        self.index.get(&e).copied()
    }

    /// `e` as a polynomial (a constant denominator, nothing inverted), or
    /// `None`.
    pub(crate) fn polynomial(&self, ctx: &Ctx<'_>, e: Expr) -> Result<Option<Polynomial>, Error> {
        let Some(reading) = self.read(ctx, e)? else {
            return Ok(None);
        };
        let Some(denominator) = reading.denominator.constant_value() else {
            return Ok(None);
        };
        if !reading.nonzero.is_empty() || denominator.is_zero() {
            return Ok(None);
        }
        if self.cancels_atom(ctx, e, &reading.numerator)? {
            return Ok(None);
        }
        if denominator == Gaussian::ONE {
            return Ok(Some(reading.numerator));
        }
        Ok(Some(
            reading
                .numerator
                .scale(&denominator.reciprocal(ctx.run())?, ctx)?,
        ))
    }

    fn atom(&self, e: Expr) -> Option<Polynomial> {
        self.index
            .get(&e)
            .map(|&index| Polynomial::atom(self.list.len(), index))
    }

    fn read_power(&self, ctx: &Ctx<'_>, base: Expr, power: i64) -> Result<Option<Reading>, Error> {
        let Some(base) = self.read(ctx, base)? else {
            return Ok(None);
        };
        power_reading(ctx, base, power)
    }
}

pub(super) fn power_reading(
    ctx: &Ctx<'_>,
    base: Reading,
    power: i64,
) -> Result<Option<Reading>, Error> {
    let magnitude = power.unsigned_abs();
    let (Some(top), Some(bottom)) = (
        base.numerator.power(magnitude, ctx)?,
        base.denominator.power(magnitude, ctx)?,
    ) else {
        return Ok(None);
    };
    let mut nonzero = base.nonzero;
    if power >= 0 {
        // Exponent zero does not make an undefined base defined.
        if power == 0 && !base.denominator.is_one() {
            nonzero.push(base.denominator);
        }
        return Ok(Some(Reading {
            numerator: top,
            denominator: bottom,
            nonzero,
        }));
    }
    // A reciprocal of the zero polynomial (an unexpanded zero such as
    // `(x+1)^2 - x^2 - 2*x - 1`) is undefined everywhere: it must never
    // become a zero denominator, which would make every cross product
    // zero (docs/design/checker-extraction.md, B1). Not read here.
    if base.numerator.is_zero() {
        return Ok(None);
    }
    nonzero.push(base.denominator);
    nonzero.push(base.numerator);
    Ok(Some(Reading {
        numerator: bottom,
        denominator: top,
        nonzero,
    }))
}

pub(super) fn is_arithmetic(function: cedar_kernel::FunctionId) -> bool {
    function == BuiltinFunction::Add.id()
        || function == BuiltinFunction::Multiply.id()
        || function == BuiltinFunction::Power.id()
}

/// Whether the power's arguments are `(-1, 1/2)`: the imaginary unit.
pub(super) fn is_imaginary_unit(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    let [base, exponent] = arguments else {
        return Ok(false);
    };
    let minus_one = matches!(ctx.view(*base)?, NodeView::Integer(n) if n.to_i64() == Some(-1));
    Ok(minus_one
        && matches!(ctx.view(*exponent)?, NodeView::Rational(q)
            if q.numerator().to_i64() == Some(1) && q.denominator().to_i64() == Some(2)))
}

pub(super) fn integer_exponent(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Option<i64>, Error> {
    let [_, exponent] = arguments else {
        return Ok(None);
    };
    Ok(match ctx.view(*exponent)? {
        NodeView::Integer(value) => value
            .to_i64()
            .filter(|n| n.unsigned_abs() <= MAXIMUM_EXPONENT),
        _ => None,
    })
}

pub(super) fn add(
    ctx: &Ctx<'_>,
    left: &Reading,
    right: &Reading,
) -> Result<Option<Reading>, Error> {
    if left.denominator.is_one() && right.denominator.is_one() {
        // Polynomials: no cross-multiplication.
        let mut nonzero = left.nonzero.clone();
        nonzero.extend(right.nonzero.iter().cloned());
        return Ok(Some(Reading {
            numerator: left.numerator.add(&right.numerator, ctx)?,
            denominator: left.denominator.clone(),
            nonzero,
        }));
    }
    let (Some(a), Some(b), Some(denominator)) = (
        left.numerator.multiply(&right.denominator, ctx)?,
        right.numerator.multiply(&left.denominator, ctx)?,
        left.denominator.multiply(&right.denominator, ctx)?,
    ) else {
        return Ok(None);
    };
    let mut nonzero = left.nonzero.clone();
    nonzero.extend(right.nonzero.iter().cloned());
    Ok(Some(Reading {
        numerator: a.add(&b, ctx)?,
        denominator,
        nonzero,
    }))
}

pub(super) fn multiply(
    ctx: &Ctx<'_>,
    left: &Reading,
    right: &Reading,
) -> Result<Option<Reading>, Error> {
    let denominator = if right.denominator.is_one() {
        Some(left.denominator.clone())
    } else if left.denominator.is_one() {
        Some(right.denominator.clone())
    } else {
        left.denominator.multiply(&right.denominator, ctx)?
    };
    let (Some(numerator), Some(denominator)) =
        (left.numerator.multiply(&right.numerator, ctx)?, denominator)
    else {
        return Ok(None);
    };
    let mut nonzero = left.nonzero.clone();
    nonzero.extend(right.nonzero.iter().cloned());
    Ok(Some(Reading {
        numerator,
        denominator,
        nonzero,
    }))
}

/// Whether `target` occurs in `e` (in arguments, heads, guards, or bodies).
pub(crate) fn mentions(ctx: &Ctx<'_>, e: Expr, target: Expr) -> Result<bool, Error> {
    let mut seen = IdSet::default();
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        if e == target {
            return Ok(true);
        }
        if !seen.insert(e) {
            continue;
        }
        match ctx.view(e)? {
            NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                pending.push(head);
                pending.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                pending.push(value);
                pending.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } => pending.push(body),
            _ => {}
        }
    }
    Ok(false)
}
