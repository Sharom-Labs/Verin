//! How large an expression is as one fraction of polynomials: what
//! simplifying, integrating, and solving it cost, known before they start.

use std::collections::HashMap;

use verin_kernel::{BuiltinFunction as F, Ctx, Error, Expr, NodeView};

use crate::build;

/// The widest expression another area is asked to work on.
const WIDEST: u64 = 2_000;

/// The degree in each generator.
type Degrees = HashMap<Expr, u64>;

#[derive(Clone, Default)]
struct Fraction {
    above: Degrees,
    /// Factors with their exponents, and the degrees in each factor.
    below: HashMap<Expr, (u64, Degrees)>,
}

/// Whether other areas can work on `e` with little time and memory.
pub(crate) fn is_narrow(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(width(ctx, e)? <= WIDEST)
}

/// The most terms that the numerator and the denominator of `e` can have,
/// with every function in it as a generator; for the arguments of these
/// functions too, the largest counts.
pub(crate) fn width(ctx: &Ctx<'_>, e: Expr) -> Result<u64, Error> {
    let mut reader = Reader {
        ctx,
        known: HashMap::new(),
        widest: 1,
    };
    let whole = reader.read(e)?;
    reader.measure(&whole);
    Ok(reader.widest)
}

struct Reader<'c, 'w> {
    ctx: &'c Ctx<'w>,
    known: HashMap<Expr, Fraction>,
    widest: u64,
}

impl Reader<'_, '_> {
    fn measure(&mut self, fraction: &Fraction) {
        let terms = |degrees: &Degrees| {
            degrees.values().fold(1u64, |product, degree| {
                product.saturating_mul(degree.saturating_add(1))
            })
        };
        let size = terms(&fraction.above).saturating_add(terms(&denominator(&fraction.below)));
        self.widest = self.widest.max(size);
    }

    fn read(&mut self, e: Expr) -> Result<Fraction, Error> {
        if let Some(known) = self.known.get(&e) {
            return Ok(known.clone());
        }
        self.ctx.check()?;
        let fraction = self.read_new(e)?;
        self.known.insert(e, fraction.clone());
        Ok(fraction)
    }

    fn read_new(&mut self, e: Expr) -> Result<Fraction, Error> {
        let ctx = self.ctx;
        let NodeView::Call {
            function,
            arguments,
        } = ctx.view(e)?
        else {
            return match ctx.view(e)? {
                NodeView::Integer(_) | NodeView::Rational(_) => Ok(Fraction::default()),
                NodeView::Guarded { value, .. } => self.read(value),
                _ => Ok(generator(e, 1)),
            };
        };
        if function == F::Add.id() {
            let mut terms = Vec::with_capacity(arguments.len());
            let mut below = HashMap::<Expr, (u64, Degrees)>::new();
            for &term in arguments {
                let term = self.read(term)?;
                for (factor, (exponent, degrees)) in &term.below {
                    let entry = below.entry(*factor).or_insert_with(|| (0, degrees.clone()));
                    entry.0 = entry.0.max(*exponent);
                }
                terms.push(term);
            }
            let whole = denominator(&below);
            let mut above = Degrees::new();
            for term in terms {
                let own = denominator(&term.below);
                let mut degrees = term.above;
                for (generator, degree) in &whole {
                    let missing = degree - own.get(generator).copied().unwrap_or(0).min(*degree);
                    raise(&mut degrees, *generator, missing);
                }
                for (generator, degree) in degrees {
                    let entry = above.entry(generator).or_insert(0);
                    *entry = (*entry).max(degree);
                }
            }
            return Ok(Fraction { above, below });
        }
        if function == F::Multiply.id() {
            let mut product = Fraction::default();
            for &factor in arguments {
                let factor = self.read(factor)?;
                for (generator, degree) in factor.above {
                    raise(&mut product.above, generator, degree);
                }
                for (factor, (exponent, degrees)) in factor.below {
                    let entry = product.below.entry(factor).or_insert((0, degrees));
                    entry.0 = entry.0.saturating_add(exponent);
                }
            }
            return Ok(product);
        }
        if function == F::Power.id()
            && let Some(exponent) = build::rational_value(ctx, arguments[1])?
        {
            let base = arguments[0];
            let root = exponent.denominator() != &verin_kernel::Integer::ONE;
            let size = exponent
                .numerator()
                .abs()
                .to_i64()
                .map_or(u64::MAX, i64::unsigned_abs);
            let inner = self.read(base)?;
            if root {
                self.measure(&inner);
                // One generator for all fractional powers of a base.
                let symbol = build::square_root(ctx, base)?;
                if exponent.signum() > 0 {
                    return Ok(generator(symbol, size));
                }
                let mut below = HashMap::new();
                below.insert(symbol, (size, generator(symbol, 1).above));
                return Ok(Fraction {
                    above: Degrees::new(),
                    below,
                });
            }
            let mut power = Fraction::default();
            if exponent.signum() > 0 {
                for (generator, degree) in inner.above {
                    raise(&mut power.above, generator, degree.saturating_mul(size));
                }
                for (factor, (exponent, degrees)) in inner.below {
                    power
                        .below
                        .insert(factor, (exponent.saturating_mul(size), degrees));
                }
                return Ok(power);
            }
            for (generator, degree) in denominator(&inner.below) {
                raise(&mut power.above, generator, degree.saturating_mul(size));
            }
            power.below.insert(base, (size, inner.above));
            return Ok(power);
        }
        for &argument in arguments {
            let inner = self.read(argument)?;
            self.measure(&inner);
        }
        Ok(generator(e, 1))
    }
}

fn generator(e: Expr, degree: u64) -> Fraction {
    Fraction {
        above: Degrees::from([(e, degree)]),
        below: HashMap::new(),
    }
}

fn raise(degrees: &mut Degrees, generator: Expr, by: u64) {
    if by > 0 {
        let degree = degrees.entry(generator).or_insert(0);
        *degree = degree.saturating_add(by);
    }
}

fn denominator(factors: &HashMap<Expr, (u64, Degrees)>) -> Degrees {
    let mut whole = Degrees::new();
    for (exponent, degrees) in factors.values() {
        for (generator, degree) in degrees {
            raise(&mut whole, *generator, degree.saturating_mul(*exponent));
        }
    }
    whole
}
