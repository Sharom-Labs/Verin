//! Exact identities on exponential coordinates. No construction or rewrite
//! rule is called: in a recorded step the input call is not even canonical.

use cedar_arithmetic::{Integer, Rational};
use cedar_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, IdMap, NodeView, StandardDomain,
};

use super::super::gaussian::Gaussian;
use super::arithmetic::Polynomial;
use super::reading::{self, Reading};
use super::{not_equal, split};

// Limits on this optional fast check: leave larger expressions to the
// existing fallback. The polynomial reader has its own term limits.
const MAX_DEPTH: usize = 64;
const MAX_NODES: usize = 2048;
const MAX_FREQUENCY: i64 = 4096;

#[derive(Clone, Copy)]
enum Input<'a> {
    Expr(Expr),
    Call(FunctionId, &'a [Expr]),
}

impl<'input> Input<'input> {
    fn view<'a, 'w>(self, ctx: &Ctx<'w>) -> Result<NodeView<'a>, Error>
    where
        'input: 'a,
        'w: 'a,
    {
        match self {
            Self::Expr(e) => ctx.view(e),
            Self::Call(function, arguments) => Ok(NodeView::Call {
                function,
                arguments,
            }),
        }
    }
}

#[derive(Clone, Copy)]
enum Wave {
    Exp,
    Sin,
    Cos,
    Tan,
    Sinh,
    Cosh,
    Tanh,
}

struct Coordinates {
    symbols: Vec<Expr>,
    forms: IdMap<Expr, Linear>,
    denominator: i64,
    remaining: usize,
    hyperbolic: [Option<FunctionId>; 3],
}

/// A Gaussian-rational affine form. Terms can repeat; the signed lattice
/// coordinates add them exactly. The constant gets its own formal unit.
struct Linear {
    constant: Gaussian,
    terms: Vec<(Expr, Gaussian)>,
}

impl Linear {
    fn scalar(constant: Gaussian) -> Self {
        Self {
            constant,
            terms: Vec::new(),
        }
    }
}

fn finite_symbol(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    let facts = ctx.stored_facts(e)?;
    Ok(facts.domain.shape.is_none()
        && !facts.bits.contains(FactBits::HAS_SLOT_VALUE)
        && facts.domain.standard.contains(StandardDomain::COMPLEXES))
}

fn rational(value: &Integer) -> Gaussian {
    Gaussian::real(Rational::from_integer(value.clone()))
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Coordinates {
    fn new(ctx: &Ctx<'_>) -> Self {
        Self {
            symbols: Vec::new(),
            forms: IdMap::default(),
            denominator: 1,
            remaining: MAX_NODES,
            hyperbolic: ["sinh", "cosh", "tanh"].map(|name| ctx.registry().function(name)),
        }
    }

    fn wave(&self, id: FunctionId) -> Option<Wave> {
        if id == B::Exp.id() {
            Some(Wave::Exp)
        } else if id == B::Sin.id() {
            Some(Wave::Sin)
        } else if id == B::Cos.id() {
            Some(Wave::Cos)
        } else if id == B::Tan.id() {
            Some(Wave::Tan)
        } else if Some(id) == self.hyperbolic[0] {
            Some(Wave::Sinh)
        } else if Some(id) == self.hyperbolic[1] {
            Some(Wave::Cosh)
        } else if Some(id) == self.hyperbolic[2] {
            Some(Wave::Tanh)
        } else {
            None
        }
    }

    fn visit(&mut self, depth: usize) -> bool {
        if depth == MAX_DEPTH || self.remaining == 0 {
            return false;
        }
        self.remaining -= 1;
        true
    }

    fn symbol(&mut self, ctx: &Ctx<'_>, input: Input<'_>) -> Result<Option<Expr>, Error> {
        let Input::Expr(e) = input else {
            return Ok(None);
        };
        if !finite_symbol(ctx, e)? {
            return Ok(None);
        }
        if !self.symbols.contains(&e) {
            self.symbols.push(e);
        }
        Ok(Some(e))
    }

    fn linear(&mut self, ctx: &Ctx<'_>, e: Expr, depth: usize) -> Result<Option<Linear>, Error> {
        if !self.visit(depth) {
            return Ok(None);
        }
        Ok(Some(match ctx.view(e)? {
            NodeView::Integer(n) => Linear::scalar(rational(n)),
            NodeView::Rational(q) => Linear::scalar(Gaussian::real(q.clone())),
            NodeView::Symbol(_) => {
                if self.symbol(ctx, Input::Expr(e))?.is_none() {
                    return Ok(None);
                }
                Linear {
                    constant: Gaussian::ZERO,
                    terms: vec![(e, Gaussian::ONE)],
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id() && reading::is_imaginary_unit(ctx, arguments)? => {
                Linear::scalar(Gaussian::UNIT)
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() => {
                let mut sum = Linear::scalar(Gaussian::ZERO);
                for &arg in arguments {
                    let Some(part) = self.linear(ctx, arg, depth + 1)? else {
                        return Ok(None);
                    };
                    sum.constant = sum.constant.add(&part.constant, ctx.run())?;
                    sum.terms.extend(part.terms);
                }
                sum
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => {
                let mut scalar = Gaussian::ONE;
                let mut form = Linear::scalar(Gaussian::ONE);
                for &arg in arguments {
                    let Some(part) = self.linear(ctx, arg, depth + 1)? else {
                        return Ok(None);
                    };
                    if part.terms.is_empty() {
                        scalar = scalar.multiply(&part.constant, ctx.run())?;
                    } else if form.terms.is_empty() {
                        form = part;
                    } else {
                        return Ok(None);
                    }
                }
                form.constant = form.constant.multiply(&scalar, ctx.run())?;
                for (_, coefficient) in &mut form.terms {
                    *coefficient = coefficient.multiply(&scalar, ctx.run())?;
                }
                form
            }
            _ => return Ok(None),
        }))
    }

    fn collect(&mut self, ctx: &Ctx<'_>, input: Input<'_>, depth: usize) -> Result<bool, Error> {
        if !self.visit(depth) {
            return Ok(false);
        }
        match input.view(ctx)? {
            NodeView::Integer(_) | NodeView::Rational(_) => Ok(true),
            NodeView::Symbol(_) => Ok(self.symbol(ctx, input)?.is_some()),
            NodeView::Call {
                function,
                arguments,
            } if reading::is_arithmetic(function) => {
                let children = if function == B::Power.id() {
                    if reading::integer_exponent(ctx, arguments)?.is_none() {
                        return reading::is_imaginary_unit(ctx, arguments);
                    }
                    &arguments[..1]
                } else {
                    arguments
                };
                for &e in children {
                    if !self.collect(ctx, Input::Expr(e), depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            NodeView::Call {
                function,
                arguments: &[e],
            } if self.wave(function).is_some() => {
                if self.forms.contains_key(&e) {
                    return Ok(true);
                }
                let Some(form) = self.linear(ctx, e, depth + 1)? else {
                    return Ok(false);
                };
                for coefficient in
                    std::iter::once(&form.constant).chain(form.terms.iter().map(|(_, c)| c))
                {
                    for part in [&coefficient.real, &coefficient.imaginary] {
                        let Some(d) = part.denominator().to_i64().filter(|&d| d <= MAX_FREQUENCY)
                        else {
                            return Ok(false);
                        };
                        self.denominator = self.denominator / gcd(self.denominator, d) * d;
                        if self.denominator > MAX_FREQUENCY {
                            return Ok(false);
                        }
                    }
                }
                self.forms.insert(e, form);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn width(&self) -> usize {
        3 * self.symbols.len() + 2
    }

    fn whole(&self, numerator: Polynomial) -> Reading {
        Reading {
            numerator,
            denominator: Polynomial::constant(self.width(), Gaussian::ONE),
            nonzero: Vec::new(),
        }
    }

    fn constant(&self, value: Gaussian) -> Reading {
        self.whole(Polynomial::constant(self.width(), value))
    }

    fn frequency(&self, q: &Rational) -> Option<i64> {
        let n = q.numerator().to_i64()?;
        let d = q.denominator().to_i64()?;
        n.checked_mul(self.denominator / d)
    }

    /// exp(L) is P/Q with P,Q monomials in exp(z/d) and exp(i z/d).
    fn exponential(&self, form: &Linear, circular: bool) -> Option<(Polynomial, Polynomial)> {
        let mut signed = vec![0i64; self.width()];
        let from = self.symbols.len();
        for (e, coefficient) in &form.terms {
            let i = from + 2 * self.symbols.iter().position(|s| s == e)?;
            self.accumulate(&mut signed[i..i + 2], coefficient, circular)?;
        }
        self.accumulate(&mut signed[self.width() - 2..], &form.constant, circular)?;
        if signed
            .iter()
            .any(|n| n.unsigned_abs() > MAX_FREQUENCY as u64)
        {
            return None;
        }
        Some((
            Polynomial::monomial(signed.iter().map(|&e| e.max(0) as u32).collect()),
            Polynomial::monomial(signed.iter().map(|&e| (-e).max(0) as u32).collect()),
        ))
    }

    fn accumulate(&self, pair: &mut [i64], coefficient: &Gaussian, circular: bool) -> Option<()> {
        let a = self.frequency(&coefficient.real)?;
        let b = self.frequency(&coefficient.imaginary)?;
        let (a, b) = if circular {
            (b.checked_neg()?, a)
        } else {
            (a, b)
        };
        pair[0] = pair[0].checked_add(a)?;
        pair[1] = pair[1].checked_add(b)?;
        Some(())
    }

    fn read_wave(&self, ctx: &Ctx<'_>, wave: Wave, arg: Expr) -> Result<Option<Reading>, Error> {
        let circular = matches!(wave, Wave::Sin | Wave::Cos | Wave::Tan);
        let Some((p, q)) = self
            .forms
            .get(&arg)
            .and_then(|form| self.exponential(form, circular))
        else {
            return Ok(None);
        };
        let fraction = |numerator, denominator| {
            Some(Reading {
                numerator,
                denominator,
                nonzero: Vec::new(),
            })
        };
        if matches!(wave, Wave::Exp) {
            return Ok(fraction(p, q));
        }
        let (Some(p2), Some(q2)) = (p.multiply(&p, ctx)?, q.multiply(&q, ctx)?) else {
            return Ok(None);
        };
        let numerator = if matches!(wave, Wave::Cos | Wave::Cosh) {
            p2.add(&q2, ctx)?
        } else {
            p2.add(&q2.negate(), ctx)?
        };
        let tangent = matches!(wave, Wave::Tan | Wave::Tanh);
        let (denominator, factor) = if tangent {
            (
                p2.add(&q2, ctx)?,
                if circular {
                    Gaussian::UNIT
                } else {
                    Gaussian::ONE
                },
            )
        } else {
            let Some(pq) = p.multiply(&q, ctx)? else {
                return Ok(None);
            };
            let two = Rational::from_integer(Integer::from_i64(2));
            (
                pq,
                if matches!(wave, Wave::Sin) {
                    Gaussian {
                        real: Rational::ZERO,
                        imaginary: two,
                    }
                } else {
                    Gaussian::real(two)
                },
            )
        };
        Ok(fraction(numerator, denominator.scale(&factor, ctx)?))
    }

    fn read(&self, ctx: &Ctx<'_>, input: Input<'_>) -> Result<Option<Reading>, Error> {
        Ok(match input.view(ctx)? {
            NodeView::Integer(n) => Some(self.constant(rational(n))),
            NodeView::Rational(q) => Some(self.constant(Gaussian::real(q.clone()))),
            NodeView::Symbol(_) => {
                let Input::Expr(e) = input else {
                    return Ok(None);
                };
                self.symbols
                    .iter()
                    .position(|&s| s == e)
                    .map(|i| self.whole(Polynomial::atom(self.width(), i)))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Power.id() => {
                if let Some(power) = reading::integer_exponent(ctx, arguments)? {
                    let Some(base) = self.read(ctx, Input::Expr(arguments[0]))? else {
                        return Ok(None);
                    };
                    reading::power_reading(ctx, base, power)?
                } else if reading::is_imaginary_unit(ctx, arguments)? {
                    Some(self.constant(Gaussian::UNIT))
                } else {
                    None
                }
            }
            NodeView::Call {
                function,
                arguments,
            } if function == B::Add.id() || function == B::Multiply.id() => {
                let adding = function == B::Add.id();
                let mut value = self.constant(if adding {
                    Gaussian::ZERO
                } else {
                    Gaussian::ONE
                });
                for &e in arguments {
                    let Some(part) = self.read(ctx, Input::Expr(e))? else {
                        return Ok(None);
                    };
                    let next = if adding {
                        reading::add(ctx, &value, &part)?
                    } else {
                        reading::multiply(ctx, &value, &part)?
                    };
                    let Some(next) = next else {
                        return Ok(None);
                    };
                    value = next;
                }
                Some(value)
            }
            NodeView::Call {
                function,
                arguments: &[e],
            } => match self.wave(function) {
                Some(wave) => self.read_wave(ctx, wave, e)?,
                None => None,
            },
            _ => None,
        })
    }

    fn obstructions(
        &self,
        ctx: &Ctx<'_>,
        mut value: Reading,
        guards: &[(Expr, Expr)],
    ) -> Result<Option<Vec<Polynomial>>, Error> {
        value.nonzero.push(value.denominator);
        for &(a, b) in guards {
            let (Some(a), Some(mut b)) = (
                self.read(ctx, Input::Expr(a))?,
                self.read(ctx, Input::Expr(b))?,
            ) else {
                return Ok(None);
            };
            b.numerator = b.numerator.negate();
            let Some(difference) = reading::add(ctx, &a, &b)? else {
                return Ok(None);
            };
            value.nonzero.extend(difference.nonzero);
            value.nonzero.push(difference.denominator);
            value.nonzero.push(difference.numerator);
        }
        let mut out = Vec::new();
        for factor in value.nonzero {
            if factor.is_zero() {
                return Ok(None);
            }
            let factor = factor.remove_units(self.symbols.len());
            if !factor.is_constant() && !out.contains(&factor) {
                out.push(factor);
            }
        }
        Ok(Some(out))
    }
}

/// Check both the rational identity and equality of domains on the torus.
fn exact(
    ctx: &Ctx<'_>,
    left: Input<'_>,
    right: Input<'_>,
    left_guards: &[Expr],
    right_guards: &[Expr],
) -> Result<bool, Error> {
    let mut coordinates = Coordinates::new(ctx);
    if !coordinates.collect(ctx, left, 0)?
        || !coordinates.collect(ctx, right, 0)?
        || coordinates.forms.is_empty()
    {
        return Ok(false);
    }
    let mut read_guards =
        |own: &[Expr], other: &[Expr]| -> Result<Option<Vec<(Expr, Expr)>>, Error> {
            let mut read = Vec::new();
            for &guard in own {
                if other.contains(&guard) {
                    continue;
                }
                let Some((a, b)) = not_equal(ctx, guard)? else {
                    return Ok(None);
                };
                if !coordinates.collect(ctx, Input::Expr(a), 0)?
                    || !coordinates.collect(ctx, Input::Expr(b), 0)?
                {
                    return Ok(None);
                }
                read.push((a, b));
            }
            Ok(Some(read))
        };
    let (Some(lg), Some(rg)) = (
        read_guards(left_guards, right_guards)?,
        read_guards(right_guards, left_guards)?,
    ) else {
        return Ok(false);
    };
    let (Some(l), Some(r)) = (coordinates.read(ctx, left)?, coordinates.read(ctx, right)?) else {
        return Ok(false);
    };
    if !super::identity::crosses(ctx, coordinates.width(), &l, &r)? {
        return Ok(false);
    }
    let (Some(l), Some(r)) = (
        coordinates.obstructions(ctx, l, &lg)?,
        coordinates.obstructions(ctx, r, &rg)?,
    ) else {
        return Ok(false);
    };
    let (mut left, mut right) = (Vec::new(), Vec::new());
    Ok(
        super::identity::restrictions(ctx, coordinates.width(), &l, &mut left)?
            && super::identity::restrictions(ctx, coordinates.width(), &r, &mut right)?
            && super::identity::domains(ctx, &left, &right)?,
    )
}

pub(in crate::checkers) fn identity(ctx: &Ctx<'_>, left: Expr, right: Expr) -> Result<bool, Error> {
    let (l, lg) = split(ctx, left)?;
    let (r, rg) = split(ctx, right)?;
    exact(ctx, Input::Expr(l), Input::Expr(r), &lg, &rg)
}

pub(in crate::checkers) fn step(
    ctx: &Ctx<'_>,
    function: FunctionId,
    arguments: &[Expr],
    output: Expr,
) -> Result<bool, Error> {
    let (r, rg) = split(ctx, output)?;
    // Proving an unconditional equality with the same holes also proves
    // the step under its recorded conditions, without trusting them.
    exact(
        ctx,
        Input::Call(function, arguments),
        Input::Expr(r),
        &[],
        &rg,
    )
}
