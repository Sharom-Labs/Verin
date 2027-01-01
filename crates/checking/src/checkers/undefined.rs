//! Undefined functions at sample points: each declared function (`q` in
//! `q(t)`) is sampled as a random polynomial in its arguments, fixed for one
//! check (derived from the check's seed, the function, and the number of
//! arguments), so calls have values and jets like any other part, and a
//! wrong chain rule is refuted. A derivative head `derivative_of(q, i)` is
//! the polynomial's partial derivative, computed on the coefficients, never
//! from the symbolic rule it checks.
//!
//! Codomains are respected: a real codomain gets real coefficients (and a
//! call at non-real arguments is not evaluable), an integer one a constant
//! integer, and a value that misses the codomain's sign facts makes the
//! point say nothing.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error, Expr, FactBits, Facts, NodeView, StandardDomain};

use super::gaussian::Gaussian;
use super::points::interval;
use super::truth::satisfies;

/// The registered name of the derivative head (calculus).
const DERIVATIVE_OF: &str = "derivative_of";
/// The sets crate's function spaces.
const FUNCTIONS: &str = "Functions";

/// One term: exponents of the arguments, and the coefficient.
pub(crate) type Term = (Vec<u32>, Gaussian);

/// A sampled function: its polynomial (already differentiated for a
/// derivative head) and what its values must satisfy.
pub(crate) struct Sampled {
    pub(crate) terms: Vec<Term>,
    /// Values must be real: arguments off the real line are not evaluable.
    pub(crate) real: bool,
    pub(crate) codomain: Facts,
    /// The arguments of the codomain if it is an `Interval`, whose members
    /// its facts do not describe completely.
    pub(crate) interval: Option<[Expr; 4]>,
}

impl Sampled {
    /// Whether `value` may be a value of the function (`None`: unknown).
    pub(crate) fn admits(&self, value: &Gaussian) -> Option<bool> {
        satisfies(value, self.codomain.domain.standard, self.codomain.bits)
    }

    /// Whether the codomain constrains signs, which boxes cannot confirm.
    pub(crate) fn signed(&self) -> bool {
        let signs = FactBits::POSITIVE
            | FactBits::NEGATIVE
            | FactBits::ZERO
            | FactBits::NONZERO
            | FactBits::NONNEGATIVE
            | FactBits::NONPOSITIVE;
        self.codomain.bits.0 & signs != 0
    }
}

/// The sample of `head` called with `arity` arguments, or `None` if the
/// head is not a declared function or a derivative of one.
pub(crate) fn sample(
    ctx: &Ctx<'_>,
    seed: u128,
    head: Expr,
    arity: usize,
) -> Result<Option<Sampled>, Error> {
    let mut positions = Vec::new();
    let mut base = head;
    let derivative_of = ctx.registry().function(DERIVATIVE_OF);
    loop {
        match ctx.view(base)? {
            NodeView::Call {
                function,
                arguments: &[inner, position],
            } if Some(function) == derivative_of => {
                let NodeView::Integer(position) = ctx.view(position)? else {
                    return Ok(None);
                };
                let Some(position) = position.to_i64().and_then(|p| usize::try_from(p).ok()) else {
                    return Ok(None);
                };
                if position == 0 || position > arity {
                    return Ok(None);
                }
                positions.push(position - 1);
                base = inner;
            }
            NodeView::Symbol(_) => break,
            _ => return Ok(None),
        }
    }
    let Some(codomain) = codomain_facts(ctx, base)? else {
        return Ok(None);
    };
    let Some(head_set) = codomain_of(ctx, head)? else {
        return Ok(None);
    };
    let Some(head_codomain) = ctx.domain_facts(head_set)? else {
        return Ok(None);
    };
    // A polynomial with numbers as values is no sample of a function with
    // vectors or matrices as values.
    if codomain.domain.shape.is_some() || head_codomain.domain.shape.is_some() {
        return Ok(None);
    }
    let standard = codomain.domain.standard;
    let integral =
        standard.contains(StandardDomain::INTEGERS) || standard.contains(StandardDomain::NATURALS);
    let real = standard.contains(StandardDomain::EXTENDED_REALS);
    let mut random = Random::new(seed ^ ctx.content_digest(base)? ^ arity as u128);
    let mut terms = if integral {
        // Differentiable integer-valued functions are locally constant.
        vec![(vec![0; arity], Gaussian::from_i64(random.between(-3, 3)))]
    } else {
        polynomial(ctx, &mut random, arity, real)?
    };
    for position in positions {
        terms = differentiate(ctx, &terms, position)?;
    }
    Ok(Some(Sampled {
        terms,
        real,
        codomain: head_codomain,
        interval: interval(ctx, head_set)?,
    }))
}

/// Whether `e` is a declared function (a symbol in a function space).
pub(crate) fn is_function(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(codomain_facts(ctx, e)?.is_some())
}

/// The facts of every value of a declared function.
fn codomain_facts(ctx: &Ctx<'_>, function: Expr) -> Result<Option<Facts>, Error> {
    match codomain_of(ctx, function)? {
        Some(codomain) => ctx.domain_facts(codomain),
        None => Ok(None),
    }
}

/// The codomain of a function value's declared space.
fn codomain_of(ctx: &Ctx<'_>, function: Expr) -> Result<Option<Expr>, Error> {
    let Some(set) = ctx.facts(function)?.domain.custom else {
        return Ok(None);
    };
    let NodeView::Call {
        function: space,
        arguments: &[codomain, _],
    } = ctx.view(set)?
    else {
        return Ok(None);
    };
    if ctx.registry().function(FUNCTIONS) != Some(space) {
        return Ok(None);
    }
    Ok(Some(codomain))
}

/// Every monomial of total degree at most 3 (2 for three or four
/// arguments, 1 beyond) with a small nonzero coefficient: complex unless
/// the values must be real.
fn polynomial(
    ctx: &Ctx<'_>,
    random: &mut Random,
    arity: usize,
    real: bool,
) -> Result<Vec<Term>, Error> {
    let degree = match arity {
        0..=2 => 3,
        3 | 4 => 2,
        _ => 1,
    };
    let mut exponents = Vec::new();
    monomials(arity, degree, &mut vec![0; arity], 0, &mut exponents);
    let mut terms = Vec::with_capacity(exponents.len());
    for exponent in exponents {
        let mut coefficient = Gaussian::real(random.coefficient(ctx)?);
        if !real && random.between(0, 2) != 0 {
            coefficient.imaginary = random.coefficient(ctx)?;
        }
        terms.push((exponent, coefficient));
    }
    Ok(terms)
}

/// Exponent vectors of total degree at most `left` from `position` on.
fn monomials(
    arity: usize,
    left: u32,
    current: &mut Vec<u32>,
    position: usize,
    out: &mut Vec<Vec<u32>>,
) {
    if position == arity {
        out.push(current.clone());
        return;
    }
    for power in 0..=left {
        current[position] = power;
        monomials(arity, left - power, current, position + 1, out);
    }
    current[position] = 0;
}

/// The partial derivative along argument `position` (from 0).
fn differentiate(ctx: &Ctx<'_>, terms: &[Term], position: usize) -> Result<Vec<Term>, Error> {
    let mut out = Vec::with_capacity(terms.len());
    for (exponents, coefficient) in terms {
        let power = exponents[position];
        if power == 0 {
            continue;
        }
        let mut lowered = exponents.clone();
        lowered[position] = power - 1;
        let scaled = coefficient.multiply(&Gaussian::from_i64(i64::from(power)), ctx.run())?;
        out.push((lowered, scaled));
    }
    Ok(out)
}

/// SplitMix64, seeded per function.
struct Random(u64);

impl Random {
    fn new(seed: u128) -> Random {
        Random((seed as u64) ^ ((seed >> 64) as u64) ^ 0x5bd1_e995_5bd1_e995)
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn between(&mut self, low: i64, high: i64) -> i64 {
        low + (self.next() % (high - low + 1) as u64) as i64
    }

    /// A small nonzero rational: `±1..3` over `1..2`.
    fn coefficient(&mut self, ctx: &Ctx<'_>) -> Result<Rational, Error> {
        let magnitude = self.between(1, 3);
        let sign = if self.between(0, 1) == 0 { -1 } else { 1 };
        let denominator = self.between(1, 2);
        Ok(Rational::new(
            Integer::from_i64(sign * magnitude),
            Integer::from_i64(denominator),
            ctx.run(),
        )?)
    }
}
