//! Pinned OpenSymbolicRules proposals. Matching is bounded and operates on
//! canonical Verin calls; the search still decides equality independently.

mod pattern;

use std::sync::OnceLock;
use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FactBits, FunctionId, StandardDomain};
use verin_osr::{Domain, Rule, Term, data};

use crate::rewrite::small_integer;
pub(crate) use pattern::{Bindings, Shape};
use pattern::{Pattern, compile, instantiate, matches};

const HEADS: usize = 8;

fn slot(head: FunctionId) -> Option<usize> {
    Shape::call(head)
        .index()
        .checked_sub(1)
        .filter(|&i| i < HEADS)
}

#[derive(Default)]
pub(crate) struct Packs {
    trig: Option<&'static Index>,
    algebra: Option<&'static Index>,
}

pub(crate) struct Move {
    rule: &'static Rule,
    pattern: Pattern,
    replacement: Pattern,
    integer_powers: bool,
}

type Index = [Bucket; HEADS];

#[derive(Default)]
struct Bucket {
    rules: Vec<Move>,
    // A bit for each rule in the bucket, keyed by a shallow argument shape.
    // Commutative heads are indexed in both orders; the matcher still checks
    // the nested structure and repeated variables.
    first: [u32; Shape::COUNT],
    second: [u32; Shape::COUNT],
    unary: u32,
    binary: u32,
}

impl Bucket {
    fn insert(&mut self, rule: Move, head: B) {
        let Pattern::Call(_, args) = &rule.pattern else {
            unreachable!("indexed OSR root")
        };
        let bit = 1_u32
            .checked_shl(self.rules.len() as u32)
            .expect("small pinned rule bucket");
        let mut mark = |a: Option<Shape>, b: Option<Shape>| {
            for i in 0..Shape::COUNT {
                if a.is_none_or(|a| a.index() == i) {
                    self.first[i] |= bit;
                }
                if b.is_none_or(|b| b.index() == i) {
                    self.second[i] |= bit;
                }
            }
        };
        match args.as_slice() {
            [a] => {
                mark(a.shape(), None);
                self.unary |= bit;
            }
            [a, b] => {
                mark(a.shape(), b.shape());
                if head == B::Add || head == B::Multiply {
                    mark(b.shape(), a.shape());
                }
                self.binary |= bit;
            }
            _ => unreachable!("indexed unary or binary rule"),
        }
        self.rules.push(rule);
    }
    fn candidates(&'static self, first: Shape, second: Option<Shape>) -> Candidates {
        Candidates {
            rules: &self.rules,
            mask: self.first[first.index()]
                & match second {
                    Some(second) => self.binary & self.second[second.index()],
                    None => self.unary,
                },
        }
    }
}

fn index(rules: &'static verin_osr::RuleSet) -> Index {
    let mut index = std::array::from_fn(|_| Bucket::default());
    for rule in &rules.rules {
        let pattern =
            compile(&rule.pattern, &rule.variables).expect("supported pinned OSR pattern");
        let replacement =
            compile(&rule.replacement, &rule.variables).expect("supported pinned OSR replacement");
        let Pattern::Call(root, _) = pattern else {
            unreachable!("OSR pattern must have a head")
        };
        let slot = slot(root.id()).expect("indexed OSR head");
        index[slot].insert(
            Move {
                rule,
                pattern,
                replacement,
                integer_powers: rule.id.starts_with("algebra.power."),
            },
            root,
        );
    }
    index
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
        static TRIG: OnceLock<Index> = OnceLock::new();
        static ALGEBRA: OnceLock<Index> = OnceLock::new();
        Self {
            trig: trig.then(|| TRIG.get_or_init(|| index(data::trigonometry()))),
            algebra: algebra.then(|| ALGEBRA.get_or_init(|| index(data::algebra()))),
        }
    }

    pub(crate) fn moves(
        &self,
        head: FunctionId,
        first: Shape,
        second: Option<Shape>,
        circular: bool,
    ) -> [Candidates; 2] {
        if self.trig.is_none() && self.algebra.is_none() {
            return Default::default();
        }
        let Some(i) = slot(head) else {
            return Default::default();
        };
        [
            self.trig
                .filter(|_| circular)
                .map_or_else(Candidates::default, |pack| {
                    pack[i].candidates(first, second)
                }),
            self.algebra.map_or_else(Candidates::default, |pack| {
                pack[i].candidates(first, second)
            }),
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
        let mut real = true;
        for x in bindings.iter() {
            let facts = ctx.facts(x)?;
            if !facts.is_finite_scalar() {
                return Ok(None);
            }
            real &= facts.domain.standard.contains(real_domains());
        }
        let domain = if self.rule.is_certified(Domain::Complex) {
            Domain::Complex
        } else if real && self.rule.is_certified(Domain::Real) {
            Domain::Real
        } else {
            return Ok(None);
        };
        for condition in &self.rule.conditions {
            if !proved(ctx, condition, &self.rule.variables, bindings)? {
                return Ok(None);
            }
        }
        // OSR's arith1#power is the integer-power operation for this pack.
        // Verin's negative powers are partial: require a nonzero base when
        // an exponent has not been proved nonnegative.
        if self.integer_powers && !power_domain(ctx, &self.pattern, bindings)? {
            return Ok(None);
        }
        let theorem = self
            .rule
            .record(domain)
            .and_then(|v| v.theorem.as_deref())
            .expect("certified OSR record has a theorem");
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

fn proved(
    ctx: &Ctx<'_>,
    condition: &Term,
    variables: &[String],
    bindings: &Bindings,
) -> Result<bool, Error> {
    let Term::Apply(relation, args) = condition else {
        return Ok(false);
    };
    let [left, right] = args.as_slice() else {
        return Ok(false);
    };
    let Some(x) = compile(left, variables)
        .map(|p| instantiate(ctx, &p, bindings))
        .transpose()?
        .flatten()
    else {
        return Ok(false);
    };
    let facts = ctx.facts(x)?;
    Ok(
        if relation.is("set1", "in") && matches!(right, Term::Symbol(s) if s.is("setname1", "Z")) {
            facts.domain.standard.contains(int_domains())
        } else if matches!(right, Term::Integer(0)) {
            match (relation.cd.as_str(), relation.name.as_str()) {
                ("relation1", "neq") => nonzero(ctx, x)?,
                ("relation1", "gt") => {
                    facts.domain.standard.contains(real_domains())
                        && facts.bits.contains(FactBits::POSITIVE)
                }
                ("relation1", "geq") => {
                    facts.domain.standard.contains(real_domains())
                        && facts
                            .bits
                            .contains(FactBits::POSITIVE | FactBits::NONNEGATIVE)
                }
                _ => false,
            }
        } else {
            false
        },
    )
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
        && let [base, exp] = args.as_slice()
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
    for p in args {
        if !power_domain(ctx, p, bindings)? {
            return Ok(false);
        }
    }
    Ok(true)
}
