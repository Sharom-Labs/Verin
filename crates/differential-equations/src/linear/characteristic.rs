//! Roots of a characteristic polynomial as expressions, real where the
//! problem is.

use verin_kernel::{Error, Expr, Truth};

use crate::build;
use crate::field::{ConstantField, Field};
use crate::polynomial::Polynomial;
use crate::problem::Solver;
use crate::reading::{Constant, Reader};

/// The most factors whose discriminant has an unknown sign that are told
/// apart.
const SIGNS: usize = 3;

/// What a root `r` stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scale {
    /// `exp(r x)`.
    Exponential,
    /// `xʳ`.
    Power,
}

/// A root, or with a `frequency` `b` the pair `rate ± ⅈ b`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mode {
    pub rate: Expr,
    pub frequency: Option<Expr>,
    pub multiplicity: usize,
    /// The index of the irreducible factor.
    pub factor: usize,
}

/// The roots where the `conditions` hold, all distinct where `nonzero`
/// does not vanish.
#[derive(Clone, Debug)]
pub struct Case {
    pub modes: Vec<Mode>,
    pub conditions: Vec<Expr>,
    pub nonzero: Vec<Expr>,
}

/// The monic irreducible factors of `p` with multiplicities, in the order
/// [`Mode::factor`] counts them.
pub fn factors(
    reader: &Reader<'_, '_, '_, '_>,
    p: &Polynomial<Constant>,
) -> Result<Vec<(Polynomial<Constant>, usize)>, Error> {
    reader.f.constants.factor(p)
}

/// The roots of `p` with multiplicities, or `None` when one has no formula,
/// or none that is real or a pair where `real` asks for it.
pub fn cases(
    solver: &Solver<'_, '_>,
    reader: &Reader<'_, '_, '_, '_>,
    p: &Polynomial<Constant>,
    real: bool,
) -> Result<Option<Vec<Case>>, Error> {
    let ctx = solver.ctx;
    let k = reader.f.constants;
    let mut found = vec![Case {
        modes: Vec::new(),
        conditions: Vec::new(),
        nonzero: Vec::new(),
    }];
    let mut unknown_signs = 0;
    for (index, (factor, multiplicity)) in factors(reader, p)?.into_iter().enumerate() {
        let mode = |rate: Expr, frequency: Option<Expr>| Mode {
            rate,
            frequency,
            multiplicity,
            factor: index,
        };
        match factor.degree_or_zero() {
            1 => {
                let root = reader.constant(&k.negate(&factor.coefficient(k, 0))?)?;
                for case in &mut found {
                    case.modes.push(mode(root, None));
                }
            }
            2 => {
                // t² + b t + c with the roots -b/2 ± √d, d = b²/4 - c.
                let half = k.multiply(&factor.coefficient(k, 1), &k.ratio(1, 2)?)?;
                let d = k.subtract(&k.multiply(&half, &half)?, &factor.coefficient(k, 0))?;
                let center = reader.constant(&k.negate(&half)?)?;
                let opposite = reader.constant(&k.negate(&d)?)?;
                let d = build::rewritten(ctx, "factor", reader.constant(&d)?)?;
                let opposite = build::rewritten(ctx, "factor", opposite)?;
                let root = build::square_root(ctx, d)?;
                let pair = [
                    mode(build::add(ctx, &[center, root])?, None),
                    mode(build::subtract(ctx, center, root)?, None),
                ];
                if !real || !build::is_real(ctx, d)? {
                    for case in &mut found {
                        case.modes.extend(pair);
                        case.nonzero.push(d);
                    }
                    continue;
                }
                let wave = mode(center, Some(build::square_root(ctx, opposite)?));
                let positive = build::nonnegative(ctx, d)?;
                let negative = build::nonnegative(ctx, opposite)?;
                let defined = "the coefficients of the equation are defined";
                let known = (
                    build::decide(ctx, positive)?.where_defined(defined),
                    build::decide(ctx, negative)?.where_defined(defined),
                );
                match known {
                    (Truth::True, _) | (_, Truth::False) => {
                        for case in &mut found {
                            case.modes.extend(pair);
                            case.nonzero.push(d);
                        }
                    }
                    (_, Truth::True) | (Truth::False, _) => {
                        for case in &mut found {
                            case.modes.push(wave);
                            case.nonzero.push(d);
                        }
                    }
                    _ => {
                        unknown_signs += 1;
                        if unknown_signs > SIGNS {
                            return Ok(None);
                        }
                        let mut split = Vec::with_capacity(2 * found.len());
                        for case in found {
                            let mut above = case.clone();
                            above.modes.extend(pair);
                            above.conditions.push(positive);
                            above.nonzero.push(d);
                            let mut below = case;
                            below.modes.push(wave);
                            below.conditions.push(negative);
                            below.nonzero.push(d);
                            split.push(above);
                            split.push(below);
                        }
                        found = split;
                    }
                }
            }
            degree => {
                let t = solver.symbol(false)?;
                let mut terms = Vec::new();
                for (power, c) in factor.coefficients().iter().enumerate() {
                    let c = reader.constant(c)?;
                    let power = build::power(ctx, t, power as i64)?;
                    terms.push(build::multiply(ctx, &[c, power])?);
                }
                let e = build::add(ctx, &terms)?;
                let roots = solver.services.solve(ctx, e, t)?;
                if roots.values.len() != degree {
                    return Ok(None);
                }
                for root in &roots.values {
                    // Real constants would lose the real and imaginary parts
                    // of a conjugate pair.
                    if real && !build::is_real(ctx, root.value)? {
                        return Ok(None);
                    }
                    for case in &mut found {
                        case.modes.push(mode(root.value, None));
                        build::add_condition(ctx, &mut case.conditions, root.condition)?;
                    }
                }
            }
        }
    }
    Ok(Some(found))
}

/// `exp(r x) xʲ` or `xʳ log(x)ʲ` for each root and each `j` below its
/// multiplicity, with `cos` and `sin` for a pair. On the real line `|x|`
/// takes the place of `x` in a power that is not an integer and in the
/// logarithm: the equation is the same for `-x`.
pub fn independent_functions(
    solver: &Solver<'_, '_>,
    x: Expr,
    modes: &[Mode],
    scale: Scale,
    real: bool,
) -> Result<Vec<Expr>, Error> {
    let ctx = solver.ctx;
    let base = if real { build::magnitude(ctx, x)? } else { x };
    let time = match scale {
        Scale::Exponential => x,
        Scale::Power => build::logarithm(ctx, base)?,
    };
    let mut functions = Vec::new();
    for mode in modes {
        let growth = match scale {
            Scale::Exponential => {
                let exponent = build::multiply(ctx, &[mode.rate, x])?;
                build::exponential(ctx, exponent)?
            }
            Scale::Power => {
                let integral =
                    build::rational_value(ctx, mode.rate)?.is_some_and(|value| value.is_integer());
                ctx.power(if integral { x } else { base }, mode.rate)?
            }
        };
        for repeat in 0..mode.multiplicity {
            let secular = build::power(ctx, time, repeat as i64)?;
            match mode.frequency {
                None => functions.push(build::multiply(ctx, &[secular, growth])?),
                Some(frequency) => {
                    let phase = build::multiply(ctx, &[frequency, time])?;
                    for name in ["cos", "sin"] {
                        let wave = build::call(ctx, name, &[phase])?;
                        functions.push(build::multiply(ctx, &[secular, growth, wave])?);
                    }
                }
            }
        }
    }
    Ok(functions)
}
