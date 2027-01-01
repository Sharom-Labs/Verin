//! The independent parts ("atoms") of an expression, and the expression as
//! a rational function of them.
//!
//! - `exp(u)`, `b^u`, and the trigonometric and hyperbolic functions become
//!   powers of `exp(v)` for the terms `v` of their arguments, by
//!   `exp(a + b) = exp(a) exp(b)`, `b^u = exp(u log(b))` for `b ≠ 0`, and
//!   `sin(u) = (exp(ⅈu) - exp(-ⅈu))/(2ⅈ)`. These hold on all of ℂ.
//! - `b^(p/q)` is the power `p` of the principal root `b^(1/q)`, which holds
//!   for every `b ≠ 0`; the root satisfies `t^q = b`.
//! - `|u|` of a real `u` is `(u²)^(1/2)`, and `sign(u) = |u|/u` for `u ≠ 0`.
//! - The real part and the conjugate of a real `u` are `u`.
//! - Anything else is opaque.
//!
//! So a rational function of the atoms that is zero modulo the relations of
//! the roots is zero for every value of the symbols where it is defined.

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, Integer, NodeView, Rational};

use crate::build;
use crate::field::{Field, ParameterField, ParameterFraction};

#[derive(Clone, Debug, PartialEq)]
pub enum Atom {
    Opaque(Expr),
    /// `exp(argument / parts)`.
    Exponential {
        argument: Expr,
        parts: i64,
    },
    /// `base^(1/index)`, the principal value.
    Root {
        base: Expr,
        index: i64,
    },
}

#[derive(Clone, Debug)]
pub struct Atoms {
    /// The first one is always the root of `-1`, for `ⅈ`.
    pub atoms: Vec<Atom>,
    /// Nonvanishing that reading relied on beyond the expression's own
    /// definedness.
    pub conditions: Vec<Expr>,
    /// What holds at every point of interest.
    assumed: Vec<Expr>,
}

/// `coefficient · rest`.
struct Term {
    coefficient: Rational,
    rest: Expr,
}

/// A term with its rational factor apart; the rest of a number is `1`.
fn split(ctx: &Ctx<'_>, e: Expr) -> Result<Term, Error> {
    if let Some(value) = build::rational_value(ctx, e)? {
        return Ok(Term {
            coefficient: value,
            rest: build::integer(ctx, 1)?,
        });
    }
    let mut coefficient = Rational::ONE;
    let mut rest = Vec::new();
    for factor in build::factors(ctx, e)? {
        match build::rational_value(ctx, factor)? {
            Some(value) => coefficient = coefficient.multiply(&value, ctx.run())?,
            None => rest.push(factor),
        }
    }
    Ok(Term {
        coefficient,
        rest: build::multiply(ctx, &rest)?,
    })
}

/// The terms of an exponent, multiplied out.
fn exponent_terms(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Term>, Error> {
    let expanded = build::rewritten(ctx, "expand", e)?;
    let expanded = match ctx.view(expanded)? {
        NodeView::Guarded { value, .. } => value,
        _ => expanded,
    };
    build::terms(ctx, expanded)?
        .into_iter()
        .map(|term| split(ctx, term))
        .collect()
}

/// What a call is, for reading.
enum Shape {
    Sum(Vec<Expr>),
    Product(Vec<Expr>),
    Power(Expr, Expr),
    Exponential(Expr),
    Sine(Expr),
    Cosine(Expr),
    Tangent(Expr),
    /// `sinh`, `cosh`, `tanh`: the same without `ⅈ`.
    HyperbolicSine(Expr),
    HyperbolicCosine(Expr),
    HyperbolicTangent(Expr),
    /// Of a real argument.
    Magnitude(Expr),
    Sign(Expr),
    Number(Rational),
    Guarded(Expr, Vec<Expr>),
    Opaque,
}

fn shape(ctx: &Ctx<'_>, e: Expr, assumed: &[Expr]) -> Result<Shape, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Integer(value) => Shape::Number(Rational::from_integer(value.clone())),
        NodeView::Rational(value) => Shape::Number(value.clone()),
        NodeView::Guarded { value, conditions } => Shape::Guarded(value, conditions.to_vec()),
        NodeView::Call {
            function,
            arguments,
        } => {
            if function == F::Add.id() {
                return Ok(Shape::Sum(arguments.to_vec()));
            }
            if function == F::Multiply.id() {
                return Ok(Shape::Product(arguments.to_vec()));
            }
            if let &[base, exponent] = arguments
                && function == F::Power.id()
            {
                return Ok(Shape::Power(base, exponent));
            }
            let &[argument] = arguments else {
                return Ok(Shape::Opaque);
            };
            if function == F::Exp.id() {
                Shape::Exponential(argument)
            } else if function == F::Sin.id() {
                Shape::Sine(argument)
            } else if function == F::Cos.id() {
                Shape::Cosine(argument)
            } else if function == F::Tan.id() {
                Shape::Tangent(argument)
            } else if function == F::Sqrt.id() {
                Shape::Power(argument, build::ratio(ctx, 1, 2)?)
            } else if function == F::Magnitude.id() {
                if build::is_real_where(ctx, argument, assumed)? {
                    Shape::Magnitude(argument)
                } else {
                    Shape::Opaque
                }
            } else if build::is_call(ctx, e, "sign")?
                && build::is_real_where(ctx, argument, assumed)?
            {
                Shape::Sign(argument)
            } else if (build::is_call(ctx, e, "real_part")? || build::is_call(ctx, e, "conjugate")?)
                && build::is_real_where(ctx, argument, assumed)?
            {
                Shape::Guarded(argument, Vec::new())
            } else if build::is_call(ctx, e, "sinh")? {
                Shape::HyperbolicSine(argument)
            } else if build::is_call(ctx, e, "cosh")? {
                Shape::HyperbolicCosine(argument)
            } else if build::is_call(ctx, e, "tanh")? {
                Shape::HyperbolicTangent(argument)
            } else {
                Shape::Opaque
            }
        }
        _ => Shape::Opaque,
    })
}

impl Atoms {
    pub fn new(ctx: &Ctx<'_>) -> Result<Self, Error> {
        Ok(Atoms {
            atoms: vec![Atom::Root {
                base: build::integer(ctx, -1)?,
                index: 2,
            }],
            conditions: Vec::new(),
            assumed: Vec::new(),
        })
    }

    /// For points that satisfy the `assumed` conditions.
    pub fn assuming(ctx: &Ctx<'_>, assumed: &[Expr]) -> Result<Self, Error> {
        let mut atoms = Self::new(ctx)?;
        atoms.assumed = assumed.to_vec();
        Ok(atoms)
    }

    /// Adds the atoms of `e`. The atoms in the base of a root come before
    /// it.
    pub fn collect(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
        ctx.check()?;
        match shape(ctx, e, &self.assumed)? {
            Shape::Number(_) => {}
            Shape::Sum(parts) | Shape::Product(parts) => {
                for part in parts {
                    self.collect(ctx, part)?;
                }
            }
            Shape::Guarded(value, conditions) => {
                for condition in conditions {
                    build::add_condition(ctx, &mut self.conditions, condition)?;
                }
                self.collect(ctx, value)?;
            }
            Shape::Power(base, exponent) => match build::rational_value(ctx, exponent)? {
                Some(value) => self.collect_power(ctx, base, &value)?,
                None => {
                    for term in exponent_terms(ctx, exponent)? {
                        self.collect_power_term(ctx, base, &term)?;
                    }
                }
            },
            Shape::Exponential(argument)
            | Shape::HyperbolicSine(argument)
            | Shape::HyperbolicCosine(argument)
            | Shape::HyperbolicTangent(argument) => {
                for term in exponent_terms(ctx, argument)? {
                    self.collect_exponential(ctx, &term)?;
                }
            }
            Shape::Sine(argument) | Shape::Cosine(argument) | Shape::Tangent(argument) => {
                for term in exponent_terms(ctx, turned(ctx, argument)?)? {
                    self.collect_exponential(ctx, &term)?;
                }
            }
            Shape::Magnitude(argument) => {
                let square = build::power(ctx, argument, 2)?;
                self.collect_power(ctx, square, &half(ctx)?)?;
            }
            Shape::Sign(argument) => {
                let square = build::power(ctx, argument, 2)?;
                self.collect_power(ctx, square, &half(ctx)?)?;
                self.collect(ctx, argument)?;
                let condition = build::nonzero(ctx, argument)?;
                build::add_condition(ctx, &mut self.conditions, condition)?;
            }
            Shape::Opaque => {
                if !self.atoms.contains(&Atom::Opaque(e)) {
                    self.atoms.push(Atom::Opaque(e));
                }
            }
        }
        Ok(())
    }

    fn collect_power(
        &mut self,
        ctx: &Ctx<'_>,
        base: Expr,
        exponent: &Rational,
    ) -> Result<(), Error> {
        self.collect(ctx, base)?;
        let Some(index) = exponent.denominator().to_i64() else {
            return Err(too_large());
        };
        if index == 1 {
            return Ok(());
        }
        for atom in &mut self.atoms {
            if let Atom::Root {
                base: known,
                index: old,
            } = atom
                && *known == base
            {
                *old = least_common_multiple(*old, index)?;
                return Ok(());
            }
        }
        self.atoms.push(Atom::Root { base, index });
        Ok(())
    }

    /// For a term `c · rest` of the exponent of `base`.
    fn collect_power_term(&mut self, ctx: &Ctx<'_>, base: Expr, term: &Term) -> Result<(), Error> {
        if term.rest == build::integer(ctx, 1)? {
            return self.collect_power(ctx, base, &term.coefficient);
        }
        let condition = build::nonzero(ctx, base)?;
        build::add_condition(ctx, &mut self.conditions, condition)?;
        let argument = build::multiply(ctx, &[term.rest, build::logarithm(ctx, base)?])?;
        let split = split(ctx, argument)?;
        self.collect_exponential(
            ctx,
            &Term {
                coefficient: split.coefficient.multiply(&term.coefficient, ctx.run())?,
                rest: split.rest,
            },
        )
    }

    fn collect_exponential(&mut self, ctx: &Ctx<'_>, term: &Term) -> Result<(), Error> {
        // exp(c log(v)) = v^c.
        if let Some(&[argument]) = build::arguments_of(ctx, term.rest, F::Log)? {
            return self.collect_power(ctx, argument, &term.coefficient);
        }
        let Some(own) = term.coefficient.denominator().to_i64() else {
            return Err(too_large());
        };
        for atom in &mut self.atoms {
            if let Atom::Exponential { argument, parts } = atom
                && *argument == term.rest
            {
                *parts = least_common_multiple(*parts, own)?;
                return Ok(());
            }
        }
        self.atoms.push(Atom::Exponential {
            argument: term.rest,
            parts: own,
        });
        Ok(())
    }

    /// The expression an atom stands for.
    pub fn expression(&self, ctx: &Ctx<'_>, index: usize) -> Result<Expr, Error> {
        match &self.atoms[index] {
            Atom::Opaque(e) => Ok(*e),
            Atom::Exponential { argument, parts } => {
                let share = build::ratio(ctx, 1, *parts)?;
                build::exponential(ctx, build::multiply(ctx, &[share, *argument])?)
            }
            Atom::Root { base, index } => ctx.power(*base, build::ratio(ctx, 1, *index)?),
        }
    }
}

fn half(ctx: &Ctx<'_>) -> Result<Rational, Error> {
    Ok(Rational::new(
        Integer::ONE,
        Integer::from_i64(2),
        ctx.run(),
    )?)
}

/// `ⅈ u`.
fn turned(ctx: &Ctx<'_>, u: Expr) -> Result<Expr, Error> {
    build::multiply(ctx, &[build::imaginary_unit(ctx)?, u])
}

fn too_large() -> Error {
    Error::new(
        verin_kernel::ErrorKind::RewriteNotFound,
        "an exponent is too large to read",
    )
}

fn least_common_multiple(a: i64, b: i64) -> Result<i64, Error> {
    let (mut x, mut y) = (a, b);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    (a / x).checked_mul(b).ok_or_else(too_large)
}

/// Reads expressions whose atoms are all in `atoms`, which has as many as
/// `k` has parameters.
pub struct AtomReader<'a, 'c, 'w> {
    pub k: &'a ParameterField<'c, 'w>,
    pub atoms: &'a Atoms,
}

impl AtomReader<'_, '_, '_> {
    fn power(&self, a: &ParameterFraction, exponent: i64) -> Result<ParameterFraction, Error> {
        power(self.k, a, exponent)
    }

    /// `ⅈ`, a power of the first atom.
    pub fn imaginary_unit(&self) -> Result<ParameterFraction, Error> {
        let ctx = self.k.ctx;
        self.read_power(build::integer(ctx, -1)?, &half(ctx)?)
    }

    fn find(&self, wanted: impl Fn(&Atom) -> bool) -> Result<(usize, &Atom), Error> {
        self.atoms
            .atoms
            .iter()
            .enumerate()
            .find(|(_, atom)| wanted(atom))
            .ok_or_else(|| crate::internal("an atom was not collected"))
    }

    pub fn read(&self, e: Expr) -> Result<ParameterFraction, Error> {
        let k = self.k;
        let ctx = k.ctx;
        k.check()?;
        Ok(match shape(ctx, e, &self.atoms.assumed)? {
            Shape::Number(value) => k.rational(&value),
            Shape::Sum(parts) => {
                let mut sum = k.zero();
                for part in parts {
                    sum = k.add(&sum, &self.read(part)?)?;
                }
                sum
            }
            Shape::Product(parts) => {
                let mut product = k.one();
                for part in parts {
                    product = k.multiply(&product, &self.read(part)?)?;
                }
                product
            }
            Shape::Guarded(value, _) => self.read(value)?,
            Shape::Power(base, exponent) => match build::rational_value(ctx, exponent)? {
                Some(value) => self.read_power(base, &value)?,
                None => {
                    let mut product = k.one();
                    for term in exponent_terms(ctx, exponent)? {
                        let factor = self.read_power_term(base, &term)?;
                        product = k.multiply(&product, &factor)?;
                    }
                    product
                }
            },
            Shape::Exponential(argument) => self.read_exponential(argument)?,
            Shape::Sine(argument) => {
                let value = self.read_exponential(turned(ctx, argument)?)?;
                k.divide(
                    &self.half_difference(&value, false)?,
                    &self.imaginary_unit()?,
                )?
            }
            Shape::Cosine(argument) => {
                self.half_difference(&self.read_exponential(turned(ctx, argument)?)?, true)?
            }
            Shape::Tangent(argument) => {
                let value = self.read_exponential(turned(ctx, argument)?)?;
                let below = k.multiply(
                    &self.half_difference(&value, true)?,
                    &self.imaginary_unit()?,
                )?;
                k.divide(&self.half_difference(&value, false)?, &below)?
            }
            Shape::HyperbolicSine(argument) => {
                self.half_difference(&self.read_exponential(argument)?, false)?
            }
            Shape::HyperbolicCosine(argument) => {
                self.half_difference(&self.read_exponential(argument)?, true)?
            }
            Shape::HyperbolicTangent(argument) => {
                let value = self.read_exponential(argument)?;
                k.divide(
                    &self.half_difference(&value, false)?,
                    &self.half_difference(&value, true)?,
                )?
            }
            Shape::Magnitude(argument) => {
                self.read_power(build::power(ctx, argument, 2)?, &half(ctx)?)?
            }
            Shape::Sign(argument) => {
                let size = self.read_power(build::power(ctx, argument, 2)?, &half(ctx)?)?;
                let argument = self.read(argument)?;
                if k.is_zero(&argument) {
                    return Err(undefined());
                }
                k.divide(&size, &argument)?
            }
            Shape::Opaque => k.parameter(self.find(|atom| *atom == Atom::Opaque(e))?.0)?,
        })
    }

    /// `(a + 1/a)/2` or `(a - 1/a)/2`.
    fn half_difference(
        &self,
        a: &ParameterFraction,
        sum: bool,
    ) -> Result<ParameterFraction, Error> {
        let k = self.k;
        let inverse = k.inverse(a)?;
        let both = if sum {
            k.add(a, &inverse)?
        } else {
            k.subtract(a, &inverse)?
        };
        k.multiply(&both, &k.ratio(1, 2)?)
    }

    fn read_power(&self, base: Expr, exponent: &Rational) -> Result<ParameterFraction, Error> {
        if exponent.is_integer() {
            let Some(exponent) = exponent.numerator().to_i64() else {
                return Err(too_large());
            };
            return self.power(&self.read(base)?, exponent);
        }
        let (position, atom) =
            self.find(|atom| matches!(atom, Atom::Root { base: known, .. } if *known == base))?;
        let Atom::Root { index, .. } = atom else {
            return Err(crate::internal("an atom changed its kind"));
        };
        let root = self.k.parameter(position)?;
        self.power(&root, share(exponent, *index)?)
    }

    fn read_power_term(&self, base: Expr, term: &Term) -> Result<ParameterFraction, Error> {
        let ctx = self.k.ctx;
        if term.rest == build::integer(ctx, 1)? {
            return self.read_power(base, &term.coefficient);
        }
        let argument = build::multiply(ctx, &[term.rest, build::logarithm(ctx, base)?])?;
        let split = split(ctx, argument)?;
        self.read_exponential_term(&Term {
            coefficient: split.coefficient.multiply(&term.coefficient, ctx.run())?,
            rest: split.rest,
        })
    }

    fn read_exponential(&self, argument: Expr) -> Result<ParameterFraction, Error> {
        let mut product = self.k.one();
        for term in exponent_terms(self.k.ctx, argument)? {
            product = self
                .k
                .multiply(&product, &self.read_exponential_term(&term)?)?;
        }
        Ok(product)
    }

    fn read_exponential_term(&self, term: &Term) -> Result<ParameterFraction, Error> {
        if let Some(&[argument]) = build::arguments_of(self.k.ctx, term.rest, F::Log)? {
            return self.read_power(argument, &term.coefficient);
        }
        let (position, atom) = self.find(
            |atom| matches!(atom, Atom::Exponential { argument, .. } if *argument == term.rest),
        )?;
        let Atom::Exponential { parts, .. } = atom else {
            return Err(crate::internal("an atom changed its kind"));
        };
        self.power(
            &self.k.parameter(position)?,
            share(&term.coefficient, *parts)?,
        )
    }
}

/// `value · parts`, an integer.
fn share(value: &Rational, parts: i64) -> Result<i64, Error> {
    let below = value.denominator().to_i64().ok_or_else(too_large)?;
    let above = value.numerator().to_i64().ok_or_else(too_large)?;
    above.checked_mul(parts / below).ok_or_else(too_large)
}

pub(super) fn undefined() -> Error {
    Error::new(
        verin_kernel::ErrorKind::Undefined { condition: None },
        "the expression is defined nowhere",
    )
}

pub(super) fn power(
    k: &ParameterField<'_, '_>,
    a: &ParameterFraction,
    exponent: i64,
) -> Result<ParameterFraction, Error> {
    /// Powers above this are not multiplied out.
    const EXPONENT: u64 = 256;
    let size = exponent.unsigned_abs();
    if size > EXPONENT {
        return Err(too_large());
    }
    if exponent < 0 && k.is_zero(a) {
        return Err(undefined());
    }
    let run = k.ctx.run();
    let raised = ParameterFraction {
        numerator: a
            .numerator
            .power(size, run)
            .map_err(crate::polynomial_error)?,
        denominator: a
            .denominator
            .power(size, run)
            .map_err(crate::polynomial_error)?,
    };
    if exponent < 0 {
        k.inverse(&raised)
    } else {
        Ok(raised)
    }
}
