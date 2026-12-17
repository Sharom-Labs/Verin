//! Sums with an infinite term.
//!
//! | Terms | Result | Lean |
//! |---|---|---|
//! | `∞ + ∞`, `-∞ + -∞` | the same infinity | `infinityAddInfinity`, `negativeInfinityAddNegativeInfinity` |
//! | `±∞ + t`, every other `t` a finite real | `±∞` (`D(t)` kept) | `infinityAddReal`, `negativeInfinityAddReal` |
//! | `complex_infinity + t`, every other `t` finite | `complex_infinity` (`D(t)` kept) | `complexInfinityAdd` |
//! | `∞ + -∞`, `complex_infinity` with any other infinity | `Undefined` | `MustFail.infinityMinusInfinity` |
//! | anything else (`x + ∞` for a complex `x`) | kept; finite terms still collect | — |
//!
//! All or nothing: a finite real term is absorbed only when every other
//! term is, so a kept sum never changes by adding a finite term, and the
//! rule on a settled sum with a term added agrees with the full rule.

use super::{Infinite, infinite, undefined, value};
use crate::buffer::Buffer;
use crate::{facts, guards};
use cedar_kernel::{Construction, Error, Expr, RuleOutcome};

pub fn sum(construction: &mut Construction<'_, '_>) -> Result<RuleOutcome, Error> {
    let ctx = construction.ctx();
    let arguments = construction.arguments();
    let mut first: Option<Infinite> = None;
    let mut atoms = 0;
    let mut others: Buffer<Expr, 8> = Buffer::new(arguments[0]);
    for &argument in arguments {
        match infinite(ctx, argument)? {
            Some(atom) => {
                atoms += 1;
                match first {
                    None => first = Some(atom),
                    Some(Infinite::Complex) => {
                        return Err(undefined(
                            "complex_infinity plus an infinite value is undefined",
                        ));
                    }
                    Some(seen) if seen != atom => {
                        return Err(undefined(if atom == Infinite::Complex {
                            "complex_infinity plus an infinite value is undefined"
                        } else {
                            "infinity - infinity is undefined"
                        }));
                    }
                    Some(_) => {}
                }
            }
            None => others.push(argument),
        }
    }
    let Some(atom) = first else {
        // An infinity only inside a term (`x·∞`): nothing absorbs.
        return crate::add::collect_all(construction);
    };
    let mut absorbable = true;
    for &other in others.as_slice() {
        let facts = ctx.facts(other)?;
        absorbable &= match atom {
            Infinite::Complex => facts::eligible(&facts),
            _ => facts::eligible(&facts) && facts::real(&facts),
        };
    }
    if absorbable && guards::preserve(construction, others.as_slice())? {
        if atoms > 1 {
            construction.cite(match atom {
                Infinite::Positive => "Cedar.Rules.infinityAddInfinity",
                _ => "Cedar.Rules.negativeInfinityAddNegativeInfinity",
            });
        }
        if !others.is_empty() {
            construction.cite(match atom {
                Infinite::Positive => "Cedar.Rules.infinityAddReal",
                Infinite::Negative => "Cedar.Rules.negativeInfinityAddReal",
                Infinite::Complex => "Cedar.Rules.complexInfinityAdd",
            });
        }
        return Ok(RuleOutcome::Replace(value(ctx, atom)?));
    }
    if atoms > 1 {
        construction.cite(match atom {
            Infinite::Positive => "Cedar.Rules.infinityAddInfinity",
            _ => "Cedar.Rules.negativeInfinityAddNegativeInfinity",
        });
        others.push(value(ctx, atom)?);
        return Ok(RuleOutcome::Rebuild(others.as_slice().to_vec()));
    }
    crate::add::collect_all(construction)
}
