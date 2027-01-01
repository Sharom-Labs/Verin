//! Linear equations of order two with rational coefficients: all solutions
//! built from algebraic functions, exponentials, and integrals, or the
//! proof that only zero is one.
//!
//! J. J. Kovacic, An algorithm for solving second order linear homogeneous
//! differential equations, J. Symbolic Computation 2 (1986), 3-43;
//! F. Ulmer and J.-A. Weil, Note on Kovacic's algorithm, J. Symbolic
//! Computation 22 (1996), 179-200.
//!
//! `y = exp(-∫ p/2) z` takes `y'' + p y' + q y = 0` to `z'' = r z`. One of
//! these holds:
//!
//! 1. some `z'/z` is rational;
//! 2. the product `v` of two solutions has `v²` rational;
//! 3. every solution is algebraic, and `z'/z` has degree 4, 6, or 12;
//! 4. there is no Liouvillian solution but zero.
//!
//! As in the second paper, everything stays in the field of the
//! coefficients: two solutions exponential only over a larger field are
//! conjugate, and their product belongs to case 2.

use verin_kernel::Error;

use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField};
use crate::linear_algebra;
use crate::operator::{
    ExponentialSolutions, Operator, exponential_solutions, monic, next_choice, singular_points,
    solutions_with_exponents, symmetric_square,
};
use crate::polynomial::{self, Polynomial};

/// The highest degree of the polynomial of case 3.
const DEGREE: i64 = 200;
/// The most combinations of exponents tried in case 3.
const COMBINATIONS: usize = 50_000;

/// The answer for `y'' + p y' + q y = 0`.
#[derive(Clone, Debug)]
pub enum Liouvillian<E> {
    /// Case 1: the solutions `y` with a rational `y'/y`. One of them gives
    /// the second solution by reduction of order.
    Exponential(ExponentialSolutions<E>),
    /// Case 2: `y = exp(-∫ p/2) s^(-1/4) exp(±½ ∫ √s)` for this nonzero
    /// rational `s`, whatever the branch of the roots.
    ///
    /// With `v = z₁ z₂` and the constant Wronskian `w`,
    /// `z₁'/z₁ - z₂'/z₂ = w/v`, and `s = (w/v)²`.
    Product { s: Fraction<E>, p: Fraction<E> },
    /// Case 3: every root `ω` of this polynomial (constant term first) is
    /// `y'/y` for a solution `y`, which is algebraic over
    /// `exp(-∫ p/2)`.
    Algebraic {
        logarithmic_derivative: Polynomial<Fraction<E>>,
    },
    /// Only zero, over every field of constants.
    NoneExists,
    /// Not decided, with what stands in the way.
    Open(Obstacle),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obstacle {
    /// A degree or a number of combinations above the limit.
    Limit,
    /// Conjugate singular points could have different exponents, which
    /// needs a larger field of constants.
    ConjugatePoints,
}

/// `r = p²/4 + p'/2 - q`.
pub fn normal_form<K: Field>(
    f: &FunctionField<'_, K>,
    p: &Fraction<K::Element>,
    q: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let square = f.scale(&f.multiply(p, p)?, &k.ratio(1, 4)?)?;
    let slope = f.scale(&f.derivative(p)?, &k.ratio(1, 2)?)?;
    f.subtract(&f.add(&square, &slope)?, q)
}

/// Kovacic's algorithm for an `operator` of order two.
pub fn liouvillian_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<Liouvillian<K::Element>, Error> {
    if operator.order() != 2 {
        return Err(crate::internal("Kovacic's algorithm needs order two"));
    }
    let operator = monic(f, operator)?;
    let exponential = exponential_solutions(f, &operator)?;
    if exponential.dimension() > 0 {
        return Ok(Liouvillian::Exponential(exponential));
    }
    let mut obstacle = (!exponential.complete).then_some(Obstacle::Limit);
    let p = operator.coefficient(f, 1);
    let r = normal_form(f, &p, &operator.coefficient(f, 0))?;
    match product(f, &r)? {
        Case::Found(s) => return Ok(Liouvillian::Product { s, p }),
        Case::None => {}
        Case::Open(reason) => obstacle = obstacle.or(Some(reason)),
    }
    match algebraic(f, &r)? {
        Case::Found(found) => {
            // z'/z = y'/y + p/2
            let half = f.scale(&p, &f.constants.ratio(1, 2)?)?;
            return Ok(Liouvillian::Algebraic {
                logarithmic_derivative: polynomial::translate(f, &found, &half)?,
            });
        }
        Case::None => {}
        Case::Open(reason) => obstacle = obstacle.or(Some(reason)),
    }
    Ok(match obstacle {
        Some(reason) => Liouvillian::Open(reason),
        None => Liouvillian::NoneExists,
    })
}

enum Case<T> {
    Found(T),
    None,
    Open(Obstacle),
}

/// Case 2: `s = 4 r - 2 φ' - φ²` for `φ = v'/v` with `v²` rational.
fn product<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Case<Fraction<K::Element>>, Error> {
    let k = f.constants;
    let square = symmetric_square(f, r)?;
    let mut singularities = singular_points(f, &square)?;
    // The order of v at every point is half an integer, so no exponent
    // outside of the field matters.
    for point in &mut singularities.finite {
        let extension = ExtensionField::new(k, &point.factor)?;
        keep_half_integers(&extension, &mut point.local.exponents)?;
        point.local.outside_field = false;
    }
    keep_half_integers(k, &mut singularities.infinity.exponents)?;
    singularities.infinity.outside_field = false;
    let found = solutions_with_exponents(f, &square, &singularities)?;
    for space in &found.spaces {
        for slope in space.logarithmic_derivatives(f)? {
            let twice = f.scale(&f.derivative(&slope)?, &k.integer(2)?)?;
            let s = f.subtract(
                &f.subtract(&f.scale(r, &k.integer(4)?)?, &twice)?,
                &f.multiply(&slope, &slope)?,
            )?;
            if f.is_zero(&s) {
                continue;
            }
            // v² s is the square of the Wronskian: φ = -s'/(2 s).
            let other = f.scale(&f.logarithmic_derivative(&s)?, &k.ratio(-1, 2)?)?;
            if other == slope {
                return Ok(Case::Found(s));
            }
        }
    }
    Ok(if !found.complete {
        Case::Open(Obstacle::Limit)
    } else if !found.complete_over_extensions {
        Case::Open(Obstacle::ConjugatePoints)
    } else {
        Case::None
    })
}

fn keep_half_integers<K: ConstantField>(
    k: &K,
    exponents: &mut Vec<crate::operator::Exponent<K::Element>>,
) -> Result<(), Error> {
    let two = k.integer(2)?;
    let mut kept = Vec::with_capacity(exponents.len());
    for exponent in exponents.drain(..) {
        if exponent.irregular.is_empty()
            && k.integer_value(&k.multiply(&two, &exponent.power)?)
                .is_some()
        {
            kept.push(exponent);
        }
    }
    *exponents = kept;
    Ok(())
}

/// The exponents `e` of case 3 at one factor of the denominator.
struct Place<E> {
    factor: Polynomial<E>,
    options: Vec<i64>,
}

/// Case 3: the polynomial of `ω = z'/z`, constant term first.
fn algebraic<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Case<Polynomial<Fraction<K::Element>>>, Error> {
    let k = f.constants;
    let order_at_infinity =
        r.denominator.degree_or_zero() as i64 - r.numerator.degree_or_zero() as i64;
    if f.is_zero(r) || order_at_infinity < 2 {
        return Ok(Case::None);
    }
    // For each place the spread √(1 + 4 b), which must be rational; a
    // simple pole has none.
    let mut spreads = Vec::new();
    for (factor, order) in k.factor(&r.denominator)? {
        let spread = match order {
            1 => None,
            2 => match spread_at(k, r, &factor)? {
                Some(spread) => Some(spread),
                None => return Ok(Case::None),
            },
            _ => return Ok(Case::None),
        };
        spreads.push((factor, spread));
    }
    let b = if order_at_infinity == 2 {
        r.numerator.leading_coefficient(k)
    } else {
        k.zero()
    };
    let Some(at_infinity) = rational_spread(k, &b)? else {
        return Ok(Case::None);
    };
    let mut obstacle = None;
    for degree in [4, 6, 12] {
        let mut places = Vec::with_capacity(spreads.len());
        for (factor, spread) in &spreads {
            let options = match spread {
                None => vec![12],
                Some(spread) => exponents(k, spread, degree)?,
            };
            if factor.degree() != Some(1) && options.len() > 1 {
                obstacle = Some(Obstacle::ConjugatePoints);
            }
            places.push(Place {
                factor: factor.clone(),
                options,
            });
        }
        let infinity = exponents(k, &at_infinity, degree)?;
        match algebraic_of_degree(f, r, degree, &places, &infinity)? {
            Case::Found(found) => return Ok(Case::Found(found)),
            Case::None => {}
            Case::Open(reason) => obstacle = Some(reason),
        }
    }
    Ok(match obstacle {
        Some(reason) => Case::Open(reason),
        None => Case::None,
    })
}

/// `√(1 + 4 b)` when it is a rational number.
fn rational_spread<K: ConstantField>(k: &K, b: &K::Element) -> Result<Option<K::Element>, Error> {
    let square = k.add(&k.one(), &k.multiply(&k.integer(4)?, b)?)?;
    if k.rational_value(&square).is_none() {
        return Ok(None);
    }
    k.square_root(&square)
}

/// The spread at a double pole: `b` is the coefficient of `1/(x - t)²`.
fn spread_at<K: ConstantField>(
    k: &K,
    r: &Fraction<K::Element>,
    factor: &Polynomial<K::Element>,
) -> Result<Option<K::Element>, Error> {
    let extension = ExtensionField::new(k, factor)?;
    let (_, cofactor) = polynomial::valuation(k, &r.denominator, factor)?;
    let slope = polynomial::derivative(k, factor)?;
    let modulo = |p: &Polynomial<K::Element>| -> Result<Polynomial<K::Element>, Error> {
        Ok(polynomial::divide_with_remainder(k, p, factor)?.1)
    };
    let below = polynomial::multiply(k, &cofactor, &polynomial::multiply(k, &slope, &slope)?)?;
    let b = extension.divide(&modulo(&r.numerator)?, &modulo(&below)?)?;
    if b.degree_or_zero() > 0 {
        return Ok(None);
    }
    rational_spread(k, &b.coefficient(k, 0))
}

/// The integers `6 + 12 j s/n` for `|j| ≤ n/2`, `s` the spread.
fn exponents<K: ConstantField>(k: &K, spread: &K::Element, degree: i64) -> Result<Vec<i64>, Error> {
    let mut found = Vec::new();
    for index in -(degree / 2)..=degree / 2 {
        let step = k.multiply(&k.ratio(12 * index, degree)?, spread)?;
        if let Some(step) = k.integer_value(&step) {
            found.push(6 + step);
        }
    }
    found.sort_unstable();
    found.dedup();
    Ok(found)
}

fn algebraic_of_degree<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
    n: i64,
    places: &[Place<K::Element>],
    infinity: &[i64],
) -> Result<Case<Polynomial<Fraction<K::Element>>>, Error> {
    let k = f.constants;
    let mut sizes: Vec<usize> = places.iter().map(|place| place.options.len()).collect();
    sizes.push(infinity.len());
    if sizes.contains(&0) {
        return Ok(Case::None);
    }
    let count = sizes
        .iter()
        .try_fold(1usize, |product, size| product.checked_mul(*size));
    if count.is_none_or(|count| count > COMBINATIONS) {
        return Ok(Case::Open(Obstacle::Limit));
    }
    let mut s = Polynomial::constant(k, k.one());
    for place in places {
        s = polynomial::multiply(k, &s, &place.factor)?;
    }
    let mut limited = false;
    let mut choice = vec![0; sizes.len()];
    loop {
        f.check()?;
        let chosen: Vec<i64> = choice
            .iter()
            .zip(places)
            .map(|(index, place)| place.options[*index])
            .collect();
        let total: i64 = chosen
            .iter()
            .zip(places)
            .map(|(e, place)| e * place.factor.degree_or_zero() as i64)
            .sum();
        let degree = n * (infinity[choice[places.len()]] - total);
        if degree >= 0 && degree % 12 == 0 {
            let degree = degree / 12;
            if degree > DEGREE {
                limited = true;
            } else if let Some(found) =
                algebraic_for_choice(f, r, n, places, &chosen, &s, degree as usize)?
            {
                return Ok(Case::Found(found));
            }
        }
        if !next_choice(&mut choice, &sizes) {
            break;
        }
    }
    Ok(if limited {
        Case::Open(Obstacle::Limit)
    } else {
        Case::None
    })
}

/// Kovacic's recursion: with `θ = (n/12) Σ e p'/p`, `S = Π p`,
/// `Pₙ = -P` and
/// `Pᵢ₋₁ = -S Pᵢ' + ((n - i) S' - S θ) Pᵢ - (n - i)(i + 1) S² r Pᵢ₊₁`,
/// the polynomial is `Σ Sⁱ Pᵢ ωⁱ/(n - i)!` when `P₋₁ = 0`.
fn algebraic_for_choice<K: ConstantField>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
    n: i64,
    places: &[Place<K::Element>],
    chosen: &[i64],
    s: &Polynomial<K::Element>,
    degree: usize,
) -> Result<Option<Polynomial<Fraction<K::Element>>>, Error> {
    let k = f.constants;
    let mut theta = f.zero();
    for (e, place) in chosen.iter().zip(places) {
        let slope = f.logarithmic_derivative(&f.polynomial(&place.factor))?;
        theta = f.add(&theta, &f.scale(&slope, &k.ratio(n * e, 12)?)?)?;
    }
    let s_theta = whole(&f.multiply(&f.polynomial(s), &theta)?)?;
    let square = f.polynomial(&polynomial::multiply(k, s, s)?);
    let s_square_r = whole(&f.multiply(&square, r)?)?;
    let s_slope = polynomial::derivative(k, s)?;
    let recursion = |p: &Polynomial<K::Element>| -> Result<Vec<Polynomial<K::Element>>, Error> {
        // From Pₙ down to P₋₁.
        let mut all = vec![polynomial::negate(k, p)?];
        let mut above = Polynomial::zero();
        for i in (0..=n).rev() {
            let current = all[all.len() - 1].clone();
            let weight = polynomial::subtract(
                k,
                &polynomial::scale(k, &s_slope, &k.integer(n - i)?)?,
                &s_theta,
            )?;
            let mut next = polynomial::multiply(k, &weight, &current)?;
            let slope = polynomial::derivative(k, &current)?;
            next = polynomial::subtract(k, &next, &polynomial::multiply(k, s, &slope)?)?;
            let last = polynomial::scale(k, &s_square_r, &k.integer((n - i) * (i + 1))?)?;
            next = polynomial::subtract(k, &next, &polynomial::multiply(k, &last, &above)?)?;
            above = current;
            all.push(next);
        }
        Ok(all)
    };
    let mut columns = Vec::with_capacity(degree + 1);
    for power in 0..=degree {
        f.check()?;
        let image = recursion(&Polynomial::monomial(k, k.one(), power))?;
        columns.push(image[image.len() - 1].clone());
    }
    let height = columns
        .iter()
        .map(|column| column.coefficients().len())
        .max()
        .unwrap_or(0);
    let rows = (0..height)
        .map(|power| {
            columns
                .iter()
                .map(|column| column.coefficient(k, power))
                .collect()
        })
        .collect();
    for vector in linear_algebra::null_space(k, rows, columns.len())? {
        let all = recursion(&Polynomial::new(k, vector))?;
        let mut coefficients = Vec::with_capacity(n as usize + 1);
        let mut power = Polynomial::constant(k, k.one());
        for i in 0..=n {
            let mut factorial = k.one();
            for step in 2..=(n - i) {
                factorial = k.multiply(&factorial, &k.integer(step)?)?;
            }
            let term = polynomial::multiply(k, &power, &all[(n - i) as usize])?;
            let term = polynomial::scale(k, &term, &k.inverse(&factorial)?)?;
            coefficients.push(f.polynomial(&term));
            power = polynomial::multiply(k, &power, s)?;
        }
        // A power of the polynomial of a smaller group counts once.
        let found = Polynomial::new(f, coefficients);
        let repeated = polynomial::gcd(f, &found, &polynomial::derivative(f, &found)?)?;
        let (found, _) = polynomial::divide_with_remainder(f, &found, &repeated)?;
        if satisfies_riccati(f, &found, r)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

fn whole<E: Clone>(a: &Fraction<E>) -> Result<Polynomial<E>, Error>
where
    E: PartialEq + std::fmt::Debug,
{
    if a.denominator.degree_or_zero() > 0 {
        return Err(crate::internal("a pole was not cleared"));
    }
    Ok(a.numerator.clone())
}

/// Whether the roots `ω` of `a` satisfy `ω' + ω² = r`, for a square-free
/// `a` the condition `∂a/∂x + (r - ω²) ∂a/∂ω ≡ 0 (mod a)`.
pub fn satisfies_riccati<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Polynomial<Fraction<K::Element>>,
    r: &Fraction<K::Element>,
) -> Result<bool, Error> {
    if a.degree_or_zero() == 0 {
        return Ok(false);
    }
    let slope = polynomial::derivative(f, a)?;
    if polynomial::gcd(f, a, &slope)?.degree_or_zero() > 0 {
        return Ok(false);
    }
    let in_x = polynomial::map(f, f, a, |c| f.derivative(c))?;
    let speed = Polynomial::new(f, vec![r.clone(), f.zero(), f.integer(-1)?]);
    let total = polynomial::add(f, &in_x, &polynomial::multiply(f, &speed, &slope)?)?;
    Ok(polynomial::divide_with_remainder(f, &total, a)?.1.is_zero())
}
