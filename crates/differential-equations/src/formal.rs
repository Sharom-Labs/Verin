//! The formal solutions of `L y = 0` at a singular point, all of them: the
//! exponential parts, with fractional powers and algebraic coefficients,
//! and the exponents.
//!
//! At `τ = 0` an operator of order `n` has `n` independent solutions
//! `exp(∫ E dτ/τ) Σⱼ sⱼ log(τ)ʲ` with `E` a polynomial in `τ^(-1/r)`, its
//! constant term an exponent `λ`, and power series `sⱼ` in `τ^(1/r)`. The
//! nonconstant terms of `E` are found slope by slope from the Newton polygon
//! of `L` in `δ = τ d/dτ`, as far as the slopes are positive, and `λ` from
//! the indicial polynomial that remains.
//!
//! Conjugate parts are found once. For a slope `m/e` in lowest terms the
//! edge polynomial is one in `T = cᵉ` for the coefficient `c`. With integers
//! `u m + v e = 1` and the coordinate `σ`, `τ = Tᵘ σᵉ`, the term is `Tᵛ σ⁻ᵐ`:
//! the field grows by a root `T` of an irreducible factor and by nothing
//! else. So each part found stands for exactly as many conjugates as its
//! degree, and the degrees times the multiplicities add up to `n`, which
//! [`formal_parts`] checks.
//!
//! M. van Hoeij, Formal solutions and factorization of differential
//! operators with power series coefficients, J. Symbolic Computation 24
//! (1997), 1-30; M. A. Barkatou, Rational Newton algorithm for computing
//! formal solutions of linear differential equations, ISSAC 1988, 183-195;
//! D. Duval, Rational Puiseux expansions, Compositio Mathematica 70 (1989),
//! 119-154.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField};
use crate::operator::{Operator, clear_denominators, falling_factorial};
use crate::polynomial::{self, Polynomial};

/// The largest degree of an extension that is computed in.
const DEGREE: usize = 24;
/// The largest ramification.
const RAMIFICATION: u32 = 24;

/// One class of conjugate formal solutions, over `F = K[t]/(modulus)`.
#[derive(Clone, Debug, PartialEq)]
pub struct FormalPart<E> {
    /// Monic and irreducible over the field of constants.
    pub modulus: Polynomial<E>,
    /// `τ = scale σ^ramification`.
    pub ramification: u32,
    pub scale: Polynomial<E>,
    /// `E = Σᵢ irregular[i - 1] σ⁻ⁱ + λ`; empty at a regular part, and
    /// otherwise with a nonzero last entry.
    pub irregular: Vec<Polynomial<E>>,
    /// Monic and irreducible over `F`; its roots are the exponents `λ`.
    pub exponent: Polynomial<Polynomial<E>>,
    /// The multiplicity of `λ`. Where no other part has the same irregular
    /// terms and an exponent that differs by a multiple of
    /// `1/ramification`, the solutions have `log τ` up to the power
    /// `multiplicity - 1`.
    pub multiplicity: usize,
}

impl<E: Clone + PartialEq + std::fmt::Debug> FormalPart<E> {
    /// The number of conjugate solutions it stands for, without the
    /// multiplicity.
    pub fn degree(&self) -> usize {
        self.modulus.degree_or_zero() * self.ramification as usize * self.exponent.degree_or_zero()
    }

    /// The order of growth `i/r` of `exp(∫ E dτ/τ)`, as a pair.
    pub fn slope(&self) -> (usize, u32) {
        (self.irregular.len(), self.ramification)
    }
}

/// Where the formal solutions are taken.
#[derive(Clone, Debug, PartialEq)]
pub enum Place<E> {
    /// `τ = x - point`.
    Finite(E),
    /// `τ = 1/x`.
    Infinity,
}

/// The formal parts of a nonzero `operator`, or `None` when a field or a
/// ramification passes its limit.
pub fn formal_parts<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    place: &Place<K::Element>,
) -> Result<Option<Vec<FormalPart<K::Element>>>, Error> {
    let k = f.constants;
    let (coefficients, _) = clear_denominators(f, operator)?;
    // Σ bᵢ δⁱ with (d/dτ)ⁱ = τ⁻ⁱ δ(δ - 1)⋯(δ - i + 1), and at infinity
    // (d/dx)ⁱ = τⁱ (-δ)(-δ - 1)⋯(-δ - i + 1).
    let mut in_delta = vec![f.zero(); coefficients.len()];
    for (order, a) in coefficients.iter().enumerate() {
        if a.is_zero() {
            continue;
        }
        let power = |n: usize| Polynomial::monomial(k, k.one(), n);
        let outside = match place {
            Place::Finite(point) => {
                f.fraction(&polynomial::translate(k, a, point)?, &power(order))?
            }
            Place::Infinity => {
                let reversed = Polynomial::new(k, a.coefficients().iter().rev().cloned().collect());
                f.fraction(
                    &polynomial::multiply(k, &reversed, &power(order))?,
                    &power(a.degree_or_zero()),
                )?
            }
        };
        for (index, c) in falling_factorial(k, order)?
            .coefficients()
            .iter()
            .enumerate()
        {
            let c = if *place == Place::Infinity && index % 2 == 1 {
                k.negate(c)?
            } else {
                c.clone()
            };
            in_delta[index] = f.add(&in_delta[index], &f.scale(&outside, &c)?)?;
        }
    }
    // K as K[t]/(t).
    let start = State {
        modulus: Polynomial::monomial(k, k.one(), 1),
        ramification: 1,
        scale: Polynomial::constant(k, k.one()),
        irregular: Vec::new(),
        operator: in_delta
            .iter()
            .map(|b| embedded(k, b))
            .collect::<Result<_, _>>()?,
        bound: None,
    };
    let mut parts = Vec::new();
    if !explore(k, start, &mut parts)? {
        return Ok(None);
    }
    let total: usize = parts
        .iter()
        .map(|part: &FormalPart<K::Element>| part.degree() * part.multiplicity)
        .sum();
    if total != operator.order() {
        return Err(crate::internal("formal solutions are missing"));
    }
    Ok(Some(parts))
}

/// A rational function of `σ` over the current extension.
type Coefficient<E> = Fraction<Polynomial<E>>;

/// The operator after some terms of `E` were split off.
struct State<E> {
    modulus: Polynomial<E>,
    ramification: u32,
    scale: Polynomial<E>,
    /// The terms found, as `(i, c)` for `c σ⁻ⁱ`.
    irregular: Vec<(usize, Polynomial<E>)>,
    /// `Σ bᵢ(σ) δⁱ`.
    operator: Vec<Coefficient<E>>,
    /// The next terms have an order `i` below this.
    bound: Option<usize>,
}

fn embedded<K: Field>(k: &K, b: &Fraction<K::Element>) -> Result<Coefficient<K::Element>, Error> {
    let line = ExtensionField::new(k, &Polynomial::monomial(k, k.one(), 1))?;
    Ok(Fraction {
        numerator: polynomial::map(k, &line, &b.numerator, |c| Ok(line.embed(c)))?,
        denominator: polynomial::map(k, &line, &b.denominator, |c| Ok(line.embed(c)))?,
    })
}

/// `(i, order of bᵢ, leading coefficient)` of the nonzero `bᵢ`.
fn terms<K: Field>(
    k: &K,
    operator: &[Fraction<K::Element>],
) -> Result<Vec<(usize, i64, K::Element)>, Error> {
    let lowest = |p: &Polynomial<K::Element>| {
        p.coefficients()
            .iter()
            .position(|c| !k.is_zero(c))
            .unwrap_or(0)
    };
    let mut found = Vec::new();
    for (index, b) in operator.iter().enumerate() {
        if b.numerator.is_zero() {
            continue;
        }
        let (above, below) = (lowest(&b.numerator), lowest(&b.denominator));
        let lead = k.divide(
            &b.numerator.coefficient(k, above),
            &b.denominator.coefficient(k, below),
        )?;
        found.push((index, above as i64 - below as i64, lead));
    }
    Ok(found)
}

/// Collects the parts of one state; `false` at a limit.
fn explore<K: ConstantField>(
    k: &K,
    state: State<K::Element>,
    parts: &mut Vec<FormalPart<K::Element>>,
) -> Result<bool, Error> {
    k.check()?;
    let field = ExtensionField::new(k, &state.modulus)?;
    let terms = terms(&field, &state.operator)?;
    // The slopes of the edges between the points (i, order of bᵢ), from
    // the left: those of the lower hull, all positive ones.
    let mut at = 0;
    while at < terms.len() {
        let (low, low_order, _) = terms[at];
        // The least slope from here, and the last point on it.
        let mut best: Option<(i64, i64, usize)> = None;
        for (next, (high, high_order, _)) in terms.iter().enumerate().skip(at + 1) {
            let (rise, run) = (high_order - low_order, (high - low) as i64);
            if best.is_none_or(|(r, n, _)| rise * n <= r * run) {
                best = Some((rise, run, next));
            }
        }
        let Some((rise, run, end)) = best else { break };
        if rise > 0 {
            let shared = common_divisor(rise, run);
            let (m, e) = (rise / shared, run / shared);
            if state.bound.is_none_or(|bound| m < bound as i64 * e)
                && !edge(k, &field, &state, &terms[at..=end], m, e, parts)?
            {
                return Ok(false);
            }
        }
        at = end;
    }
    // The indicial polynomial, from the lowest order.
    let lowest = terms.iter().map(|(_, order, _)| *order).min().unwrap_or(0);
    let mut indicial = vec![field.zero(); state.operator.len()];
    for (index, _, lead) in terms.iter().filter(|(_, order, _)| *order == lowest) {
        indicial[*index] = lead.clone();
    }
    let length = state.irregular.iter().map(|(i, _)| *i).max().unwrap_or(0);
    let mut irregular = vec![field.zero(); length];
    for (i, c) in &state.irregular {
        irregular[i - 1].clone_from(c);
    }
    for (exponent, multiplicity) in field.factor(&Polynomial::new(&field, indicial))? {
        parts.push(FormalPart {
            modulus: state.modulus.clone(),
            ramification: state.ramification,
            scale: state.scale.clone(),
            irregular: irregular.clone(),
            exponent,
            multiplicity,
        });
    }
    Ok(true)
}

/// The terms of slope `m/e` in `σ`, one for each irreducible factor of the
/// edge polynomial.
fn edge<K: ConstantField>(
    k: &K,
    field: &ExtensionField<'_, K>,
    state: &State<K::Element>,
    terms: &[(usize, i64, Polynomial<K::Element>)],
    m: i64,
    e: i64,
    parts: &mut Vec<FormalPart<K::Element>>,
) -> Result<bool, Error> {
    let height = |order: i64, index: usize| e * order - m * index as i64;
    let (first, lowest) = (terms[0].0, height(terms[0].1, terms[0].0));
    let mut coefficients = Vec::new();
    for (index, order, lead) in terms {
        if height(*order, *index) != lowest {
            continue;
        }
        let power = (index - first) / e as usize;
        coefficients.resize(power + 1, field.zero());
        coefficients[power] = lead.clone();
    }
    let Ok(step) = u32::try_from(e) else {
        return Ok(false);
    };
    if state.ramification.saturating_mul(step) > RAMIFICATION {
        return Ok(false);
    }
    let (u, v) = bezout(m, e);
    for (factor, _) in field.factor(&Polynomial::new(field, coefficients))? {
        // T ≠ 0, since the first coefficient is the lead of a term.
        let degree = factor.degree_or_zero() * state.modulus.degree_or_zero();
        if degree > DEGREE {
            return Ok(false);
        }
        let larger = enlarge(k, field, &factor)?;
        let extension = ExtensionField::new(k, &larger.modulus)?;
        let lift = |a: &Polynomial<K::Element>| polynomial_at(&extension, a, &larger.old);
        let scale = integer_power(&extension, &larger.root, u)?;
        let lead = integer_power(&extension, &larger.root, v)?;
        // σ = scale ρᵉ in everything found so far.
        let functions = FunctionField::new(&extension);
        let mut operator = Vec::with_capacity(state.operator.len());
        for b in &state.operator {
            let composed = |p: &Polynomial<Polynomial<K::Element>>| -> Result<_, Error> {
                let lifted = polynomial::map(field, &extension, p, &lift)?;
                composed_with_monomial(&extension, &lifted, &scale, step as usize)
            };
            operator
                .push(functions.fraction(&composed(&b.numerator)?, &composed(&b.denominator)?)?);
        }
        let mut irregular = Vec::with_capacity(state.irregular.len() + 1);
        for (i, c) in &state.irregular {
            // c σ⁻ⁱ = c scale⁻ⁱ ρ^(-e i)
            let turned = integer_power(&extension, &scale, -(*i as i64))?;
            irregular.push((i * step as usize, extension.multiply(&lift(c)?, &turned)?));
        }
        irregular.push((m as usize, lead.clone()));
        // τ = state.scale σ^r = state.scale scale^r ρ^(e r)
        let power = integer_power(&extension, &scale, i64::from(state.ramification))?;
        let total = extension.multiply(&lift(&state.scale)?, &power)?;
        let ramification = state.ramification * step;
        let turn = functions.fraction(
            &Polynomial::constant(&extension, lead),
            &Polynomial::monomial(&extension, extension.one(), m as usize),
        )?;
        let next = State {
            modulus: larger.modulus.clone(),
            ramification,
            scale: total,
            irregular,
            operator: substitute(&functions, &operator, &turn, ramification)?,
            bound: Some(m as usize),
        };
        if !explore(k, next, parts)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `p(scale ρ^step)`.
fn composed_with_monomial<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    scale: &K::Element,
    step: usize,
) -> Result<Polynomial<K::Element>, Error> {
    let mut result = vec![k.zero(); p.degree_or_zero() * step + 1];
    let mut power = k.one();
    for (index, c) in p.coefficients().iter().enumerate() {
        if index > 0 {
            power = k.multiply(&power, scale)?;
        }
        result[index * step] = k.multiply(c, &power)?;
    }
    Ok(Polynomial::new(k, result))
}

/// `Σ bᵢ (δ + u)ⁱ` with `δ = (1/r) ρ d/dρ`.
fn substitute<K: Field>(
    f: &FunctionField<'_, K>,
    operator: &[Fraction<K::Element>],
    u: &Fraction<K::Element>,
    ramification: u32,
) -> Result<Vec<Fraction<K::Element>>, Error> {
    let share = f.constants.ratio(1, i64::from(ramification))?;
    let mut sum = vec![f.zero(); operator.len()];
    let mut raised = vec![f.one()];
    for (power, b) in operator.iter().enumerate() {
        if power > 0 {
            let mut next = vec![f.zero(); raised.len() + 1];
            for (index, r) in raised.iter().enumerate() {
                let slope = f.multiply(&f.variable(), &f.derivative(r)?)?;
                let low = f.add(&f.scale(&slope, &share)?, &f.multiply(u, r)?)?;
                next[index] = f.add(&next[index], &low)?;
                next[index + 1] = f.add(&next[index + 1], r)?;
            }
            raised = next;
        }
        for (index, r) in raised.iter().enumerate() {
            sum[index] = f.add(&sum[index], &f.multiply(b, r)?)?;
        }
    }
    Ok(sum)
}

/// `K[s]/(modulus)` with the old generator and the new root in it.
struct Larger<E> {
    modulus: Polynomial<E>,
    old: Polynomial<E>,
    root: Polynomial<E>,
}

/// Adjoins a root of `factor`, monic and irreducible over the extension.
fn enlarge<K: ConstantField>(
    k: &K,
    field: &ExtensionField<'_, K>,
    factor: &Polynomial<Polynomial<K::Element>>,
) -> Result<Larger<K::Element>, Error> {
    if factor.degree() == Some(1) {
        return Ok(Larger {
            modulus: field.modulus.clone(),
            old: field.generator()?,
            root: field.negate(&factor.coefficient(field, 0))?,
        });
    }
    if field.modulus.degree() == Some(1) {
        // The elements of the field are constants.
        return Ok(Larger {
            modulus: polynomial::map(field, k, factor, |c| Ok(c.coefficient(k, 0)))?,
            old: field.generator()?,
            root: Polynomial::monomial(k, k.one(), 1),
        });
    }
    // s = T + shift t is primitive when the norm of factor(s - shift t) is
    // square-free, and t is then the common root in t of the modulus and
    // of factor(s - shift t).
    let (modulus, shift) = field.primitive_element(factor)?;
    let extension = ExtensionField::new(k, &modulus)?;
    let s = extension.generator()?;
    let own = polynomial::map(k, &extension, &field.modulus, |c| Ok(extension.embed(c)))?;
    // factor(s - shift t) as a polynomial in t.
    let argument = Polynomial::new(&extension, vec![s.clone(), extension.integer(-shift)?]);
    let mut other = Polynomial::zero();
    for c in factor.coefficients().iter().rev() {
        let c = polynomial::map(k, &extension, c, |c| Ok(extension.embed(c)))?;
        let product = polynomial::multiply(&extension, &other, &argument)?;
        other = polynomial::add(&extension, &product, &c)?;
    }
    let common = polynomial::gcd(&extension, &own, &other)?;
    if common.degree() != Some(1) {
        return Err(crate::internal("an element is not primitive"));
    }
    let old = extension.negate(&common.coefficient(&extension, 0))?;
    let turned = extension.multiply(&extension.integer(shift)?, &old)?;
    Ok(Larger {
        root: extension.subtract(&s, &turned)?,
        modulus,
        old,
    })
}

/// `a(at)` for a polynomial over the field of constants.
fn polynomial_at<K: Field>(
    extension: &ExtensionField<'_, K>,
    a: &Polynomial<K::Element>,
    at: &Polynomial<K::Element>,
) -> Result<Polynomial<K::Element>, Error> {
    let mut value = extension.zero();
    for c in a.coefficients().iter().rev() {
        value = extension.add(&extension.multiply(&value, at)?, &extension.embed(c))?;
    }
    Ok(value)
}

fn integer_power<K: Field>(k: &K, a: &K::Element, exponent: i64) -> Result<K::Element, Error> {
    let base = if exponent < 0 {
        k.inverse(a)?
    } else {
        a.clone()
    };
    let mut value = k.one();
    for _ in 0..exponent.unsigned_abs() {
        k.check()?;
        value = k.multiply(&value, &base)?;
    }
    Ok(value)
}

fn common_divisor(a: i64, b: i64) -> i64 {
    if b == 0 {
        a.abs()
    } else {
        common_divisor(b, a % b)
    }
}

/// `(u, v)` with `u a + v b = 1` for coprime positive numbers, and
/// `0 ≤ u < b`.
fn bezout(a: i64, b: i64) -> (i64, i64) {
    let u = (0..b).find(|u| (u * a - 1).rem_euclid(b) == 0).unwrap_or(0);
    (u, (1 - u * a) / b)
}
