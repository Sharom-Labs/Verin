//! Pinned OpenSymbolicRules proposals. Matching is bounded and operates on
//! canonical Verin calls; the search still decides equality independently.

mod pattern;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, StandardDomain};

use crate::rewrite::small_integer;
pub(crate) use pattern::{Bindings, Shape};
use pattern::{Pattern, instantiate, matches};

#[derive(Default)]
pub(crate) struct Packs {
    trig: bool,
    algebra: bool,
}

pub(crate) struct Move {
    real: Option<&'static str>,
    complex: Option<&'static str>,
    pattern: Pattern,
    replacement: Pattern,
    conditions: &'static [(usize, Test)],
    integer_powers: bool,
}

enum Test {
    Integer,
    Nonzero,
    Positive,
    Nonnegative,
}

struct Bucket {
    rules: &'static [Move],
    first: [u32; Shape::COUNT],
    second: [u32; Shape::COUNT],
    unary: u32,
    binary: u32,
    commutative: u32,
}

include!(concat!(env!("OUT_DIR"), "/osr.rs"));

impl Bucket {
    fn candidates(&'static self, first: Shape, second: Option<Shape>) -> Candidates {
        Candidates {
            rules: self.rules,
            mask: match second {
                Some(second) => {
                    let (a, b) = (first.index(), second.index());
                    self.binary
                        & ((self.first[a] & self.second[b])
                            | (self.commutative & self.first[b] & self.second[a]))
                }
                None => self.unary & self.first[first.index()],
            },
        }
    }
}

#[derive(Default)]
pub(crate) struct Candidates {
    rules: &'static [Move],
    mask: u32,
}

impl Candidates {
    pub(crate) fn is_empty(&self) -> bool {
        self.mask == 0
    }
}

impl Iterator for Candidates {
    type Item = &'static Move;
    fn next(&mut self) -> Option<Self::Item> {
        if self.mask == 0 {
            return None;
        }
        let i = self.mask.trailing_zeros() as usize;
        self.mask &= self.mask - 1;
        self.rules.get(i)
    }
}

impl Packs {
    pub(crate) fn new(trig: bool, algebra: bool) -> Self {
        Self { trig, algebra }
    }

    pub(crate) fn moves(
        &self,
        head: FunctionId,
        first: Shape,
        second: Option<Shape>,
        circular: bool,
    ) -> [Candidates; 2] {
        if !self.trig && !self.algebra {
            return Default::default();
        }
        let Some(i) = slot(head) else {
            return Default::default();
        };
        [
            if self.trig && circular {
                TRIG[i].candidates(first, second)
            } else {
                Candidates::default()
            },
            if self.algebra {
                ALGEBRA[i].candidates(first, second)
            } else {
                Candidates::default()
            },
        ]
    }
}

impl Move {
    pub(crate) fn bindings(
        &self,
        ctx: &Ctx<'_>,
        arguments: &[Expr],
    ) -> Result<Option<Bindings>, Error> {
        matches(ctx, &self.pattern, arguments)
    }

    pub(crate) fn propose(
        &self,
        ctx: &Ctx<'_>,
        input: Expr,
        bindings: &Bindings,
    ) -> Result<Option<(Expr, &'static str)>, Error> {
        for (i, test) in self.conditions {
            let Some(x) = bindings.get(*i) else {
                return Ok(None);
            };
            if !test.proved(ctx, x)? {
                return Ok(None);
            }
        }
        let mut real = true;
        for x in bindings.iter() {
            let facts = ctx.facts(x)?;
            if !facts.is_finite_scalar() {
                return Ok(None);
            }
            real &= facts.domain.standard.contains(real_domains());
        }
        let Some(theorem) = self.complex.or(self.real.filter(|_| real)) else {
            return Ok(None);
        };
        // OSR's arith1#power is the integer-power operation for this pack.
        // Verin's negative powers are partial: require a nonzero base when
        // an exponent has not been proved nonnegative.
        if self.integer_powers && !power_domain(ctx, &self.pattern, bindings)? {
            return Ok(None);
        }
        let Some(output) = instantiate(ctx, &self.replacement, bindings)? else {
            return Ok(None);
        };
        Ok((input != output).then_some((output, theorem)))
    }
}

fn int_domains() -> u16 {
    StandardDomain::INTEGERS | StandardDomain::NATURALS
}
fn real_domains() -> u16 {
    int_domains() | StandardDomain::RATIONALS | StandardDomain::REALS
}

impl Test {
    fn proved(&self, ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
        let facts = ctx.facts(x)?;
        Ok(match self {
            Self::Integer => facts.domain.standard.contains(int_domains()),
            Self::Nonzero => facts
                .bits
                .contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE),
            Self::Positive => {
                facts.domain.standard.contains(real_domains())
                    && facts.bits.contains(FactBits::POSITIVE)
            }
            Self::Nonnegative => {
                facts.domain.standard.contains(real_domains())
                    && facts
                        .bits
                        .contains(FactBits::POSITIVE | FactBits::NONNEGATIVE)
            }
        })
    }
}

fn nonzero(ctx: &Ctx<'_>, x: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(x)?
        .bits
        .contains(FactBits::NONZERO | FactBits::POSITIVE | FactBits::NEGATIVE))
}

fn power_domain(ctx: &Ctx<'_>, shape: &Pattern, bindings: &Bindings) -> Result<bool, Error> {
    let Pattern::Call(head, args) = shape else {
        return Ok(true);
    };
    if *head == B::Power
        && let [base, exp] = *args
    {
        let (Some(base), Some(exp)) = (
            instantiate(ctx, base, bindings)?,
            instantiate(ctx, exp, bindings)?,
        ) else {
            return Ok(false);
        };
        let f = ctx.facts(exp)?;
        if !f.domain.standard.contains(int_domains())
            || (!f.bits.contains(FactBits::NONNEGATIVE | FactBits::POSITIVE)
                && !small_integer(ctx, exp)?.is_some_and(|n| n >= 0)
                && !nonzero(ctx, base)?)
        {
            return Ok(false);
        }
    }
    for p in *args {
        if !power_domain(ctx, p, bindings)? {
            return Ok(false);
        }
    }
    Ok(true)
}
