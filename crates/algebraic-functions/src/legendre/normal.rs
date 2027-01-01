//! Legendre's normal forms on an interval around `v = 0`.
//!
//! Write `G = d (V − V₁)(V − V₂)` with `V₁ < V₂`, `G(0) > 0`, and `V = v²`. In each
//! case `sin φ = v √q(V)` increases from −1 to 1 on the whole interval of
//! `v` around 0 with `G > 0`, and with `Δ = √(1 − m sin²φ)`
//!
//! `dv/√G = κ dφ/Δ`, `κ > 0`:
//!
//! | Roots | `q` | `m` | `κ⁻²` | Interval |
//! |---|---|---|---|---|
//! | `0 < V₁ < V₂` | `1/V₁` | `V₁/V₂` | `d V₂` | `V < V₁` |
//! | `V₁ = −f < 0 < V₂` | `(V₂+f)/(V₂ (V+f))` | `V₂/(V₂+f)` | `−d (V₂+f)` | `V < V₂` |
//! | `V₁ = −f₁ < V₂ = −f₂ < 0` | `1/(V+f₂)` | `1 − f₂/f₁` | `d f₁` | all `v ≠ ∞` |
//!
//! In all cases `0 < m < 1`. The second kind comes from
//!
//! - `V = V₂ (1 − Δ²)`;
//! - `V = −f + (V₂+f) Δ² + (v √G/(d (V+f)))′ √G`;
//! - `V = −f₁ Δ² + (v √G/(d (V+f₂)))′ √G`;
//!
//! and the third from `1/(V − n) = −(r + (1 − r)/(1 − ν sin²φ))/n`, with `ν` and
//! `r` in [`Case::third`]. For a pole inside the interval, `ν > 1`, and the
//! principal value of `Π(ν; φ|m)` ends at the pole. There
//!
//! `Π(ν; φ|m) + Π(m/ν; φ|m) = F(φ|m) + artanh(s tan φ/Δ)/s`,
//! `s² = (ν − 1)(1 − m/ν)`
//!
//! (NIST Digital Library of Mathematical Functions, 19.7.8 with `αω = k`; the
//! real part of the last term is a logarithm of an absolute value), and
//! `m/ν < 1` belongs to a function without poles.

use verin_arithmetic::Rational;

use super::coordinate::{Chart, Coordinate};
use super::real_numbers::{Number, RealNumbers};
use super::reduction::{self, Parity};
use crate::error::Result;
use crate::field::Field;
use crate::fraction::Fraction;
use crate::polynomial::{self, Polynomial};

/// `exact √P + κ (first F(φ|m) + second E(φ|m) + Σ cᵢ Π(νᵢ; φ|m))` and the
/// elementary terms. Rational functions are in `x`.
#[derive(Clone, Debug)]
pub struct Piece<E> {
    /// `v`.
    pub coordinate: Coordinate<E>,
    /// `q` with `sin φ = v √q`.
    pub sine: Fraction<E>,
    /// The piece is for the points where `v²` is below this.
    pub bound: Option<E>,
    /// `m`.
    pub parameter: E,
    /// `κ⁻²`, positive.
    pub scale: E,
    pub exact: Fraction<E>,
    pub first: E,
    pub second: E,
    /// `(ν, c)`, every `ν < 1`.
    pub third: Vec<(E, E)>,
    pub elementary: Vec<ElementaryTerm<E>>,
}

/// With `ρ` = `radicand`, positive:
///
/// - `coefficient/√ρ · log|rational + √ρ root √P|`, or
/// - `coefficient/√ρ · arctan(root √P/√ρ)`, where `rational` is zero.
#[derive(Clone, Debug)]
pub struct ElementaryTerm<E> {
    pub kind: Kind,
    pub coefficient: E,
    pub radicand: E,
    pub rational: Fraction<E>,
    pub root: Fraction<E>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Logarithm,
    Arctangent,
}

enum Shape {
    /// `0 < V₁ < V₂`.
    BothPositive,
    /// `V₁ < 0 < V₂`.
    Mixed,
    /// `V₁ < V₂ < 0`.
    BothNegative,
}

/// The constants of a row of the table.
struct Case<E> {
    shape: Shape,
    /// `q = sine_factor/(V + offset)`, or `q = sine_factor`.
    sine_factor: E,
    /// `f` or `f₂`.
    offset: Option<E>,
    parameter: E,
    scale: E,
    bound: Option<E>,
    /// `V = α + β Δ²` up to an exact derivative.
    square: (E, E),
}

impl Case<Number> {
    fn new(numbers: &RealNumbers<'_>, chart: &Chart) -> Result<Self> {
        let k = numbers.field();
        let [low, high] = &chart.roots;
        let leading = chart.quadratic.leading_coefficient(k);
        let case = if numbers.sign(low)? > 0 {
            Case {
                shape: Shape::BothPositive,
                sine_factor: k.inverse(low)?,
                offset: None,
                parameter: k.divide(low, high)?,
                scale: k.multiply(&leading, high)?,
                bound: Some(low.clone()),
                square: (high.clone(), k.negate(high)?),
            }
        } else if numbers.sign(high)? > 0 {
            let width = k.subtract(high, low)?;
            Case {
                shape: Shape::Mixed,
                sine_factor: k.divide(&width, high)?,
                offset: Some(k.negate(low)?),
                parameter: k.divide(high, &width)?,
                scale: k.negate(&k.multiply(&leading, &width)?)?,
                bound: None,
                square: (low.clone(), width),
            }
        } else {
            Case {
                shape: Shape::BothNegative,
                sine_factor: k.one(),
                offset: Some(k.negate(high)?),
                parameter: k.subtract(&k.one(), &k.divide(high, low)?)?,
                scale: k.negate(&k.multiply(&leading, low)?)?,
                bound: None,
                square: (k.zero(), low.clone()),
            }
        };
        numbers.require_positive(&case.scale)?;
        Ok(case)
    }

    /// `(ν, r)` with `1/(V − n) = −(r + (1 − r)/(1 − ν sin²φ))/n`.
    fn third<K: Field<Element = Number>>(
        &self,
        k: &K,
        high: &Number,
        n: &Number,
    ) -> Result<(Number, Number)> {
        match (&self.shape, &self.offset) {
            (Shape::BothNegative, Some(offset)) => {
                let characteristic = k.divide(&k.add(offset, n)?, n)?;
                let ratio = k.inverse(&characteristic)?;
                Ok((characteristic, ratio))
            }
            (Shape::Mixed, Some(offset)) => {
                let quotient = k.divide(&k.add(offset, n)?, n)?;
                let characteristic = k.multiply(&self.parameter, &quotient)?;
                Ok((characteristic, k.inverse(&quotient)?))
            }
            _ => {
                let low = k.multiply(&self.parameter, high)?;
                Ok((k.divide(&low, n)?, k.zero()))
            }
        }
    }

    /// `1`, or `(V + offset)/offset`: with it, `tan φ/Δ` is `κ⁻¹ v/√G` times
    /// this.
    fn tangent_factor<K: Field<Element = Number>>(&self, k: &K) -> Result<Polynomial<Number>> {
        match &self.offset {
            None => Ok(Polynomial::one(k)),
            Some(offset) => Ok(Polynomial::new(k, vec![k.one(), k.inverse(offset)?])),
        }
    }
}

pub(super) fn piece(
    numbers: &RealNumbers<'_>,
    chart: &Chart,
    integrand: &Fraction<Rational>,
    poles: &[Number],
) -> Result<Piece<Number>> {
    let k = numbers.field();
    let coordinate = &chart.coordinate;
    let case = Case::new(numbers, chart)?;
    let (even, odd) = parts(numbers, coordinate, integrand)?;
    let poles = images(k, coordinate, poles)?;
    let even = reduction::reduce(k, &chart.quadratic, Parity::Even, &even, &poles)?;
    let odd = reduction::reduce(k, &chart.quadratic, Parity::Odd, &odd, &poles)?;

    // The first and second kinds.
    let linear = even.polynomial.coefficient(k, 1);
    let (alpha, beta) = &case.square;
    let mut first = k.add(
        &even.polynomial.coefficient(k, 0),
        &k.multiply(&linear, alpha)?,
    )?;
    let second = k.multiply(&linear, beta)?;
    let mut even_exact = even.exact;
    if let Some(offset) = &case.offset {
        let shifted = Polynomial::new(k, vec![offset.clone(), k.one()]);
        let factor = k.divide(&linear, &chart.quadratic.leading_coefficient(k))?;
        let term = Fraction::new(k, Polynomial::constant(k, factor), shifted)?;
        even_exact = even_exact.add(&term, k)?;
    }

    let in_x = InX::new(k, coordinate, &chart.quadratic)?;
    let mut elementary = odd_terms(numbers, chart, &in_x, &odd)?;

    // The third kind.
    let mut third = Vec::with_capacity(even.simple.len());
    for (n, residue) in &even.simple {
        let (characteristic, ratio) = case.third(k, &chart.roots[1], n)?;
        let scaled = k.negate(&k.divide(residue, n)?)?;
        let constant = k.multiply(&scaled, &ratio)?;
        let coefficient = k.subtract(&scaled, &constant)?;
        first = k.add(&first, &constant)?;
        let excess = k.subtract(&characteristic, &k.one())?;
        if numbers.sign(&excess)? < 0 {
            third.push((characteristic, coefficient));
            continue;
        }
        let other = k.divide(&case.parameter, &characteristic)?;
        let square = k.multiply(&excess, &k.subtract(&k.one(), &other)?)?;
        let radicand = k.multiply(&case.scale, &square)?;
        first = k.add(&first, &coefficient)?;
        third.push((other, k.negate(&coefficient)?));
        // κ artanh(s tan φ/Δ)/s = (log|1 + X| − log|1 − X|)/(2√ρ),
        // X = √ρ v (tangent factor)/√G.
        let half = k.divide(&coefficient, &k.integer(2)?)?;
        let root = in_x.over_root(&case.tangent_factor(k)?)?;
        for (coefficient, root) in [
            (half.clone(), root.clone()),
            (k.negate(&half)?, root.negate(k)?),
        ] {
            elementary.push(ElementaryTerm {
                kind: Kind::Logarithm,
                coefficient,
                radicand: radicand.clone(),
                rational: Fraction::from_polynomial(k, Polynomial::one(k)),
                root,
            });
        }
    }
    for term in &elementary {
        numbers.require_positive(&term.radicand)?;
    }

    let sine = match &case.offset {
        None => Fraction::from_polynomial(k, Polynomial::constant(k, case.sine_factor)),
        Some(offset) => Fraction::new(
            k,
            Polynomial::constant(k, case.sine_factor),
            Polynomial::new(k, vec![offset.clone(), k.one()]),
        )?,
    };
    // (v h + h₀) √G with √G = √P/ℓ².
    let exact = in_x
        .of_square(&even_exact)?
        .multiply(&in_x.variable, k)?
        .add(&in_x.of_square(&odd.exact)?, k)?
        .multiply(&in_x.inverse_square, k)?;
    Ok(Piece {
        sine: in_x.of_square(&sine)?,
        coordinate: coordinate.clone(),
        bound: case.bound,
        parameter: case.parameter,
        scale: case.scale,
        exact,
        first,
        second,
        third,
        elementary,
    })
}

/// `e` and `o` with `± R(x(v)) = e(v²) + v o(v²)`, the sign that of `dv/dx`.
fn parts(
    numbers: &RealNumbers<'_>,
    coordinate: &Coordinate<Number>,
    integrand: &Fraction<Rational>,
) -> Result<(Fraction<Number>, Fraction<Number>)> {
    let k = numbers.field();
    let over_field = Fraction::new(
        k,
        numbers.embed_polynomial(integrand.numerator()),
        numbers.embed_polynomial(integrand.denominator()),
    )?;
    let value = coordinate
        .substitute_inverse(k, &over_field)?
        .scale(&k.integer(coordinate.orientation)?, k)?;
    even_and_odd(k, &value)
}

/// `e` and `o` with `f(v) = e(v²) + v o(v²)`.
pub(super) fn even_and_odd<K: Field>(
    k: &K,
    f: &Fraction<K::Element>,
) -> Result<(Fraction<K::Element>, Fraction<K::Element>)> {
    // Times the conjugate denominator, which makes the denominator even.
    let mut conjugate = Vec::with_capacity(f.denominator().coefficients().len());
    for (i, c) in f.denominator().coefficients().iter().enumerate() {
        conjugate.push(if i % 2 == 0 { c.clone() } else { k.negate(c)? });
    }
    let conjugate = Polynomial::new(k, conjugate);
    let above = polynomial::multiply(k, f.numerator(), &conjugate)?;
    let below = polynomial::multiply(k, f.denominator(), &conjugate)?;
    let below = every_other(k, &below, 0);
    Ok((
        Fraction::new(k, every_other(k, &above, 0), below.clone())?,
        Fraction::new(k, every_other(k, &above, 1), below)?,
    ))
}

/// The coefficients with the indices `start`, `start + 2`, ….
pub(super) fn every_other<K: Field>(
    k: &K,
    p: &Polynomial<K::Element>,
    start: usize,
) -> Polynomial<K::Element> {
    let entries = p.coefficients().iter().skip(start).step_by(2);
    Polynomial::new(k, entries.cloned().collect())
}

/// The squares of the coordinates of the poles, and of `x = ∞`.
fn images<K: Field<Element = Number>>(
    k: &K,
    coordinate: &Coordinate<Number>,
    poles: &[Number],
) -> Result<Vec<Number>> {
    let mut points = Vec::with_capacity(poles.len() + 1);
    for pole in poles {
        points.extend(coordinate.at(k, pole)?);
    }
    let slope = coordinate.denominator.coefficient(k, 1);
    if !k.is_zero(&slope) {
        points.push(k.divide(&coordinate.numerator.coefficient(k, 1), &slope)?);
    }
    let mut squares: Vec<Number> = Vec::with_capacity(points.len());
    for point in points {
        let square = k.multiply(&point, &point)?;
        if !squares.contains(&square) {
            squares.push(square);
        }
    }
    Ok(squares)
}

/// Functions of `v` in terms of `x`.
struct InX<'a, K: Field> {
    k: &'a K,
    /// `v`.
    variable: Fraction<K::Element>,
    /// `V = v²`.
    square: Fraction<K::Element>,
    /// `1/ℓ²`.
    inverse_square: Fraction<K::Element>,
    /// `1/(ℓ² G)`, so `1/√G` is this times `√P`.
    inverse_root: Fraction<K::Element>,
}

impl<'a, K: Field> InX<'a, K> {
    fn new(
        k: &'a K,
        coordinate: &Coordinate<K::Element>,
        quadratic: &Polynomial<K::Element>,
    ) -> Result<Self> {
        let variable = Fraction::new(
            k,
            coordinate.numerator.clone(),
            coordinate.denominator.clone(),
        )?;
        let inverse_square = Fraction::new(
            k,
            Polynomial::one(k),
            polynomial::power(k, &coordinate.denominator, 2)?,
        )?;
        let square = variable.power(2, k)?;
        let value = compose(k, &Fraction::from_polynomial(k, quadratic.clone()), &square)?;
        Ok(InX {
            k,
            inverse_root: inverse_square.multiply(&value.inverse(k)?, k)?,
            variable,
            square,
            inverse_square,
        })
    }

    /// `f(V)`.
    fn of_square(&self, f: &Fraction<K::Element>) -> Result<Fraction<K::Element>> {
        compose(self.k, f, &self.square)
    }

    fn polynomial(&self, f: &Polynomial<K::Element>) -> Result<Fraction<K::Element>> {
        self.of_square(&Fraction::from_polynomial(self.k, f.clone()))
    }

    /// The factor of `√P` in `v f(V)/√G`.
    fn over_root(&self, f: &Polynomial<K::Element>) -> Result<Fraction<K::Element>> {
        self.polynomial(f)?
            .multiply(&self.variable, self.k)?
            .multiply(&self.inverse_root, self.k)
    }
}

fn compose<K: Field>(
    k: &K,
    f: &Fraction<K::Element>,
    inner: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>> {
    let coordinate = Coordinate {
        numerator: inner.numerator().clone(),
        denominator: inner.denominator().clone(),
        orientation: 1,
    };
    coordinate.substitute(k, f)
}

/// `∫ v o(v²) dv/√G` is half of `∫ o dV/√G`, an integral with the square root of
/// a quadratic. With `ρ` the leading coefficient of `G`, or `G(n)`:
///
/// - `∫ dV/√G = log|G′ + 2√ρ √G|/√ρ`, or `−arctan(G′/(2√−ρ √G))/√−ρ`;
/// - `∫ dV/((V − n)√G) = −log|(2ρ + G′(n)(V − n) + 2√ρ √G)/(V − n)|/√ρ`, or
///   `arctan((2ρ + G′(n)(V − n))/(2√−ρ √G))/√−ρ`.
///
/// The product of an argument of a logarithm with its conjugate is the
/// discriminant of `G`, so none has a zero.
fn odd_terms<K: Field<Element = Number>>(
    numbers: &RealNumbers<'_>,
    chart: &Chart,
    in_x: &InX<'_, K>,
    odd: &reduction::Reduced<Number>,
) -> Result<Vec<ElementaryTerm<Number>>> {
    let k = in_x.k;
    let quadratic = &chart.quadratic;
    let slope = polynomial::derivative(k, quadratic)?;
    let half = k.inverse(&k.integer(2)?)?;
    let twice = k.integer(2)?;
    let mut terms = Vec::new();
    let mut push = |rho: Number,
                    coefficient: Number,
                    above: Fraction<Number>,
                    below: Fraction<Number>|
     -> Result<()> {
        // `above/below` and `2√G/below`, or `above/(2√G)`.
        let positive = numbers.sign(&rho)? > 0;
        terms.push(if positive {
            let inverse = below.inverse(k)?;
            ElementaryTerm {
                kind: Kind::Logarithm,
                coefficient,
                radicand: rho,
                rational: above.multiply(&inverse, k)?,
                root: in_x
                    .inverse_square
                    .multiply(&inverse, k)?
                    .scale(&twice, k)?,
            }
        } else {
            ElementaryTerm {
                kind: Kind::Arctangent,
                coefficient: k.negate(&coefficient)?,
                radicand: k.negate(&rho)?,
                rational: Fraction::zero(k),
                root: above.multiply(&in_x.inverse_root, k)?.scale(&half, k)?,
            }
        });
        Ok(())
    };
    let one = Fraction::from_polynomial(k, Polynomial::one(k));
    let constant = odd.polynomial.coefficient(k, 0);
    if !k.is_zero(&constant) {
        push(
            quadratic.leading_coefficient(k),
            k.multiply(&constant, &half)?,
            in_x.polynomial(&slope)?,
            one,
        )?;
    }
    for (n, residue) in &odd.simple {
        let rho = polynomial::evaluate(k, quadratic, n)?;
        let slope = polynomial::evaluate(k, &slope, n)?;
        // 2ρ + G′(n)(V − n).
        let above = Polynomial::new(
            k,
            vec![
                k.subtract(&k.multiply(&twice, &rho)?, &k.multiply(&slope, n)?)?,
                slope,
            ],
        );
        let below = Polynomial::new(k, vec![k.negate(n)?, k.one()]);
        push(
            rho,
            k.negate(&k.multiply(residue, &half)?)?,
            in_x.polynomial(&above)?,
            in_x.polynomial(&below)?,
        )?;
    }
    Ok(terms)
}
