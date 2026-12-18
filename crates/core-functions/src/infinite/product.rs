//! Products with an infinite factor.
//!
//! | Factors | Result | Lean |
//! |---|---|---|
//! | a zero (number or proved) with an infinity | `Undefined` | `MustFail.zeroTimesInfinity` |
//! | `±∞ · c`, `c` a finite real of known sign (numbers, `pi`, positive symbols) | `±∞`, sign flipped for negative `c` (`D(c)` kept) | `infinityMultiplyPositive`, `infinityMultiplyNegative`, `negativeInfinityMultiplyPositive`, `negativeInfinityMultiplyNegative` |
//! | `±∞ · ±∞` | the infinity of the product's sign | as above (an infinity is a signed extended real) |
//! | `complex_infinity · c`, `c` finite and nonzero, or infinite | `complex_infinity` | `complexInfinityMultiply`, `complexInfinityMultiplyInfinity` |
//! | factors of unknown sign or not real (`x·∞`, `ⅈ·∞`) | kept, with the factors of known sign absorbed: `-2·x·∞` is `x·(-∞)` | as above |

use super::{Infinite, finite_real_sign, infinite, undefined, value};
use crate::buffer::Buffer;
use crate::{facts, guards};
use verin_kernel::{Construction, Error, Expr, FactBits, RuleOutcome};

pub fn product(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    let mut negative = false;
    // Whether a positive or a negative factor of known sign was absorbed.
    let mut signs = (false, false);
    let mut complex = false;
    let mut atoms = 0;
    let mut zero = false;
    let mut kept: Buffer<Expr, 8> = Buffer::new(arguments[0]);
    let mut absorbed: Buffer<Expr, 8> = Buffer::new(arguments[0]);
    // Factors absorbed only into complex_infinity (finite, nonzero, not of
    // known real sign), decided once the infinities are known.
    let mut nonzero: Buffer<Expr, 8> = Buffer::new(arguments[0]);
    for &argument in arguments {
        if let Some(atom) = infinite(ctx, argument)? {
            atoms += 1;
            match atom {
                Infinite::Positive => signs.0 = true,
                Infinite::Negative => {
                    negative = !negative;
                    signs.1 = true
                }
                Infinite::Complex => complex = true,
            }
            continue;
        }
        let facts = ctx.facts(argument)?;
        if facts::eligible(&facts) && facts.bits.contains(FactBits::ZERO) {
            zero = true;
        } else if let Some(sign) = finite_real_sign(&facts) {
            negative ^= !sign;
            if sign {
                signs.0 = true
            } else {
                signs.1 = true
            }
            absorbed.push(argument);
        } else if facts::eligible(&facts) && facts::nonzero(facts.bits) {
            nonzero.push(argument);
        } else {
            kept.push(argument);
        }
    }
    if atoms == 0 {
        // An infinity only inside a factor (`0·(x + ∞)`): left as built.
        return Ok(RuleOutcome::Keep);
    }
    if zero {
        return Err(undefined("0 * infinity is undefined"));
    }
    if complex {
        absorbed.extend_from_slice(nonzero.as_slice());
    } else {
        kept.extend_from_slice(nonzero.as_slice());
    }
    if !absorbed.is_empty() && !guards::preserve(construction, absorbed.as_slice())? {
        return Ok(RuleOutcome::Keep);
    }
    let result = if complex {
        Infinite::Complex
    } else if negative {
        Infinite::Negative
    } else {
        Infinite::Positive
    };
    if atoms == 1 && absorbed.is_empty() {
        // Only factors that stay: the product is already in this form.
        return Ok(RuleOutcome::Keep);
    }
    cite(construction, signs, atoms > 1, complex);
    let atom = value(ctx, result)?;
    if kept.is_empty() {
        return Ok(RuleOutcome::Replace(atom));
    }
    kept.push(atom);
    Ok(RuleOutcome::Rebuild(kept.as_slice().to_vec()))
}

fn cite(construction: &Construction<'_, '_>, signs: (bool, bool), several: bool, complex: bool) {
    if complex {
        construction.cite("Verin.Rules.complexInfinityMultiply");
        if several {
            construction.cite("Verin.Rules.complexInfinityMultiplyInfinity");
        }
        return;
    }
    if signs.0 {
        construction.cite("Verin.Rules.infinityMultiplyPositive");
        construction.cite("Verin.Rules.negativeInfinityMultiplyPositive");
    }
    if signs.1 {
        construction.cite("Verin.Rules.infinityMultiplyNegative");
        construction.cite("Verin.Rules.negativeInfinityMultiplyNegative");
    }
}
