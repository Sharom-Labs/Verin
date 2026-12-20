//! Second pass, fraction reading: an expression as a ratio of polynomials.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, NodeView, Rational};
use verin_polynomials::{MonomialOrder, MultivariateRationalPolynomial as Polynomial};

use super::polynomial::{constant, monomial, power_of};
use super::{Exponent, Generators, Mode, exponent};
use crate::error::{from_polynomial, internal};

/// `numerator / denominator`, the denominator never zero. Not reduced:
/// the factors common to both are what `cancel` removes.
#[derive(Clone, Debug)]
pub(crate) struct Fraction {
    pub numerator: Polynomial,
    pub denominator: Polynomial,
    /// Polynomials that must stay nonzero although no denominator shows
    /// them any more: inverting `(x + 2)/(x + 1)` moves `x + 1` up, but the
    /// input is still undefined at `x = -1`.
    pub nonzero: Vec<Polynomial>,
}

/// `e` (guards stripped) as a fraction in `generators`, collected from `e`
/// in [`Mode::Fraction`].
pub(crate) fn to_fraction(
    ctx: &Ctx<'_>,
    generators: &Generators,
    e: Expr,
) -> Result<Fraction, Error> {
    if generators.mode != Mode::Fraction {
        return Err(internal("a polynomial reading was used as a fraction"));
    }
    Reader {
        ctx,
        generators,
        memo: IdMap::default(),
    }
    .read(e)
}

struct Reader<'a, 'w> {
    ctx: &'a Ctx<'w>,
    generators: &'a Generators,
    memo: IdMap<Expr, Fraction>,
}

impl Reader<'_, '_> {
    fn whole(&self, numerator: Polynomial) -> Fraction {
        Fraction {
            denominator: constant(self.generators.count(), Rational::ONE),
            numerator,
            nonzero: Vec::new(),
        }
    }

    fn read(&mut self, e: Expr) -> Result<Fraction, Error> {
        if let Some(known) = self.memo.get(&e) {
            return Ok(known.clone());
        }
        self.ctx.check()?;
        let count = self.generators.count();
        let run = self.ctx.run();
        let result = match self.ctx.view(e)? {
            NodeView::Integer(value) => {
                self.whole(constant(count, Rational::from_integer(value.clone())))
            }
            NodeView::Rational(value) => self.whole(constant(count, value.clone())),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Add.id() => {
                if arguments.len() >= 32 {
                    self.read_wide_sum(arguments)?
                } else {
                    let mut sum = self.whole(constant(count, Rational::ZERO));
                    for &argument in arguments {
                        let term = self.read(argument)?;
                        sum = add(self.ctx, &sum, &term)?;
                    }
                    sum
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => {
                let mut product = self.whole(constant(count, Rational::ONE));
                for &argument in arguments {
                    let factor = self.read(argument)?;
                    product = Fraction {
                        numerator: product
                            .numerator
                            .multiply(&factor.numerator, run)
                            .map_err(from_polynomial)?,
                        denominator: product
                            .denominator
                            .multiply(&factor.denominator, run)
                            .map_err(from_polynomial)?,
                        nonzero: union(product.nonzero, &factor.nonzero),
                    };
                }
                product
            }
            NodeView::Call {
                function,
                arguments: &[base, power],
            } if function == BuiltinFunction::Power.id() => self.read_power(e, base, power)?,
            _ => self.variable(e, 1, 1, false)?,
        };
        self.memo.insert(e, result.clone());
        Ok(result)
    }

    #[inline(never)] // Keep the common small-sum loop in the reader.
    fn read_wide_sum(&mut self, arguments: &[Expr]) -> Result<Fraction, Error> {
        let count = self.generators.count();
        // Batch the polynomial prefix rather than repeatedly copying a
        // growing sparse numerator. Keep all guards from that prefix.
        let one = constant(count, Rational::ONE);
        let mut terms = Vec::with_capacity(arguments.len());
        let mut nonzero = Vec::new();
        for (i, &argument) in arguments.iter().enumerate() {
            let term = self.read(argument)?;
            if term.denominator != one {
                let numerator =
                    Polynomial::new(count, MonomialOrder::Lexicographic, terms, self.ctx.run())
                        .map_err(from_polynomial)?;
                let mut sum = add(
                    self.ctx,
                    &Fraction {
                        numerator,
                        denominator: one,
                        nonzero,
                    },
                    &term,
                )?;
                for &argument in &arguments[i + 1..] {
                    sum = add(self.ctx, &sum, &self.read(argument)?)?;
                }
                return Ok(sum);
            }
            terms.extend_from_slice(term.numerator.terms());
            nonzero = union(nonzero, &term.nonzero);
        }
        let numerator = Polynomial::new(count, MonomialOrder::Lexicographic, terms, self.ctx.run())
            .map_err(from_polynomial)?;
        Ok(Fraction {
            numerator,
            denominator: one,
            nonzero,
        })
    }

    fn read_power(&mut self, whole: Expr, base: Expr, power: Expr) -> Result<Fraction, Error> {
        match exponent(self.ctx, power)? {
            Exponent::Natural(n) => {
                let base = self.read(base)?;
                Ok(Fraction {
                    numerator: power_of(self.ctx, &base.numerator, n)?,
                    denominator: power_of(self.ctx, &base.denominator, n)?,
                    nonzero: base.nonzero,
                })
            }
            Exponent::NegativeInteger(n) => {
                let base = self.read(base)?;
                if base.numerator.is_zero() {
                    return Err(Error::new(
                        ErrorKind::Undefined { condition: None },
                        "division by zero: a denominator is identically zero",
                    ));
                }
                let mut nonzero = base.nonzero;
                if base.denominator.total_degree().unwrap_or(0) > 0
                    && !nonzero.contains(&base.denominator)
                {
                    nonzero.push(base.denominator.clone());
                }
                Ok(Fraction {
                    numerator: power_of(self.ctx, &base.denominator, n)?,
                    denominator: power_of(self.ctx, &base.numerator, n)?,
                    nonzero,
                })
            }
            Exponent::Root {
                numerator,
                denominator,
                negative,
            } => self.variable(base, numerator, denominator, negative),
            Exponent::Other => self.variable(whole, 1, 1, false),
        }
    }

    /// `base**(numerator/denominator)`, in the denominator when `negative`.
    fn variable(
        &self,
        base: Expr,
        numerator: u64,
        denominator: u64,
        negative: bool,
    ) -> Result<Fraction, Error> {
        let (index, power) = self
            .generators
            .lookup(base, false, numerator, denominator)?;
        let term = monomial(self.ctx, self.generators.count(), index, power)?;
        let one = constant(self.generators.count(), Rational::ONE);
        Ok(if negative {
            Fraction {
                numerator: one,
                denominator: term,
                nonzero: Vec::new(),
            }
        } else {
            Fraction {
                numerator: term,
                denominator: one,
                nonzero: Vec::new(),
            }
        })
    }
}

fn add(ctx: &Ctx<'_>, left: &Fraction, right: &Fraction) -> Result<Fraction, Error> {
    let run = ctx.run();
    let nonzero = union(left.nonzero.clone(), &right.nonzero);
    if left.denominator == right.denominator {
        return Ok(Fraction {
            numerator: left
                .numerator
                .add(&right.numerator, run)
                .map_err(from_polynomial)?,
            denominator: left.denominator.clone(),
            nonzero,
        });
    }
    let cross = left
        .numerator
        .multiply(&right.denominator, run)
        .map_err(from_polynomial)?
        .add(
            &right
                .numerator
                .multiply(&left.denominator, run)
                .map_err(from_polynomial)?,
            run,
        )
        .map_err(from_polynomial)?;
    Ok(Fraction {
        numerator: cross,
        denominator: left
            .denominator
            .multiply(&right.denominator, run)
            .map_err(from_polynomial)?,
        nonzero,
    })
}

fn union(mut left: Vec<Polynomial>, right: &[Polynomial]) -> Vec<Polynomial> {
    for polynomial in right {
        if !left.contains(polynomial) {
            left.push(polynomial.clone());
        }
    }
    left
}
