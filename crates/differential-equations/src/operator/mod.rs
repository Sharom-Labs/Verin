//! Linear differential operators `L = Σ aᵢ(x) Dⁱ` with rational
//! coefficients, `D = d/dx`: the ring `K(x)[D]` with `D a = a D + a'`.
//!
//! Solving `L y = g` starts here. The solutions that are rational
//! ([`rational_solutions`]) or have a rational logarithmic derivative
//! ([`exponential_solutions`]) are found completely over the field of
//! constants, and the latter are the right factors of order one. [`factor`]
//! splits an operator into irreducible ones, with [`right_factor`] for the
//! orders above one.

mod exponential;
mod factorization;
mod higher_factor;
mod local;
mod polynomial_solutions;
mod rational_solutions;
mod symmetric_power;

use verin_kernel::Error;

use crate::field::{Field, Fraction, FunctionField};
use crate::polynomial::{self, Polynomial};

pub use exponential::{
    ExponentialSolutions, ExponentialSpace, IntegratedParts, exponential_solutions,
    integrate_logarithmic_derivative, solutions_with_exponents,
};
pub(crate) use exponential::{next_choice, pole_part, search_exponents};
pub use factorization::{Factor, Irreducibility, factor};
pub use higher_factor::{RightFactor, right_factor};
pub use local::{
    Exponent, FinitePoint, LocalExponents, Singularities, at_infinity, at_zero, falling_factorial,
    singular_points,
};
pub use polynomial_solutions::{PolynomialSolutions, polynomial_solutions};
pub use rational_solutions::{RationalSolutions, rational_solutions};
pub use symmetric_power::{
    InducedSystem, companion, exterior_power, symmetric_power, symmetric_power_system,
    symmetric_square, symmetric_square_root,
};

#[derive(Clone, Debug, PartialEq)]
pub struct Operator<E> {
    /// The coefficient of `Dⁱ` at index `i`; never a zero one last.
    coefficients: Vec<Fraction<E>>,
}

impl<E: Clone + PartialEq + std::fmt::Debug> Operator<E> {
    pub fn new<K: Field<Element = E>>(
        f: &FunctionField<'_, K>,
        mut coefficients: Vec<Fraction<E>>,
    ) -> Self {
        while coefficients.last().is_some_and(|c| f.is_zero(c)) {
            coefficients.pop();
        }
        Operator { coefficients }
    }

    /// Multiplication by `a`.
    pub fn scalar<K: Field<Element = E>>(f: &FunctionField<'_, K>, a: Fraction<E>) -> Self {
        Self::new(f, vec![a])
    }

    /// `D - w`, whose solutions are the multiples of `exp(∫ w)`.
    pub fn first_order<K: Field<Element = E>>(
        f: &FunctionField<'_, K>,
        w: &Fraction<E>,
    ) -> Result<Self, Error> {
        Ok(Self::new(f, vec![f.negate(w)?, f.one()]))
    }

    pub fn coefficients(&self) -> &[Fraction<E>] {
        &self.coefficients
    }

    pub fn is_zero(&self) -> bool {
        self.coefficients.is_empty()
    }

    /// The order, with that of zero counted as 0.
    pub fn order(&self) -> usize {
        self.coefficients.len().saturating_sub(1)
    }

    pub fn coefficient<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
        power: usize,
    ) -> Fraction<E> {
        self.coefficients
            .get(power)
            .cloned()
            .unwrap_or_else(|| f.zero())
    }
}

pub fn add<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let length = a.coefficients.len().max(b.coefficients.len());
    let mut sum = Vec::with_capacity(length);
    for power in 0..length {
        sum.push(f.add(&a.coefficient(f, power), &b.coefficient(f, power))?);
    }
    Ok(Operator::new(f, sum))
}

/// `c · a`, the coefficients multiplied by `c` from the left.
pub fn scale<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    c: &Fraction<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let scaled = a
        .coefficients
        .iter()
        .map(|entry| f.multiply(c, entry))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Operator::new(f, scaled))
}

pub fn subtract<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    add(f, a, &scale(f, b, &f.integer(-1)?)?)
}

/// `D · a = Σ (aᵢ' Dⁱ + aᵢ Dⁱ⁺¹)`.
pub fn differentiate<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let mut result = vec![f.zero(); a.coefficients.len() + 1];
    for (power, c) in a.coefficients.iter().enumerate() {
        result[power] = f.add(&result[power], &f.derivative(c)?)?;
        result[power + 1] = c.clone();
    }
    Ok(Operator::new(f, result))
}

/// The composition `a · b`: first `b`, then `a`.
pub fn multiply<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let mut product = Operator::new(f, Vec::new());
    let mut raised = b.clone();
    for (power, c) in a.coefficients.iter().enumerate() {
        f.check()?;
        if power > 0 {
            raised = differentiate(f, &raised)?;
        }
        product = add(f, &product, &scale(f, &raised, c)?)?;
    }
    Ok(product)
}

/// A quotient and a remainder.
type Division<E> = (Operator<E>, Operator<E>);

/// `(q, r)` with `a = q b + r` and the order of `r` below that of `b`
/// (or `r = 0`); `b` nonzero.
pub fn divide_right<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Division<K::Element>, Error> {
    let Some(lead) = b.coefficients.last() else {
        return Err(crate::internal("division by the zero operator"));
    };
    let inverse = f.inverse(lead)?;
    // D^j b for every j needed: its leading coefficient is that of b.
    let steps = (a.coefficients.len()).saturating_sub(b.coefficients.len() - 1);
    let mut raised = Vec::with_capacity(steps);
    for step in 0..steps {
        raised.push(if step == 0 {
            b.clone()
        } else {
            differentiate(f, &raised[step - 1])?
        });
    }
    let mut remainder = a.clone();
    let mut quotient = vec![f.zero(); steps];
    for step in (0..steps).rev() {
        f.check()?;
        let top = remainder.coefficient(f, step + b.order());
        if f.is_zero(&top) {
            continue;
        }
        let factor = f.multiply(&top, &inverse)?;
        remainder = subtract(f, &remainder, &scale(f, &raised[step], &factor)?)?;
        quotient[step] = factor;
    }
    Ok((Operator::new(f, quotient), remainder))
}

/// `a` divided by its leading coefficient.
pub fn monic<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    match a.coefficients.last() {
        Some(lead) => scale(f, a, &f.inverse(lead)?),
        None => Ok(a.clone()),
    }
}

/// The monic greatest common right divisor: its solutions are the common
/// solutions of `a` and `b`.
pub fn greatest_common_right_divisor<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let (mut a, mut b) = (a.clone(), b.clone());
    while !b.is_zero() {
        let (_, remainder) = divide_right(f, &a, &b)?;
        a = b;
        b = remainder;
    }
    monic(f, &a)
}

/// The monic least common left multiple of nonzero operators: its
/// solutions are spanned by those of `a` and of `b`.
///
/// The extended Euclidean algorithm keeps `sᵢ a ≡ rᵢ` modulo left
/// multiples of `b`; where the remainder is zero, `s a` is the multiple.
pub fn least_common_left_multiple<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    b: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let (mut r0, mut r1) = (a.clone(), b.clone());
    let mut s0 = Operator::scalar(f, f.one());
    let mut s1 = Operator::new(f, Vec::new());
    while !r1.is_zero() {
        let (quotient, remainder) = divide_right(f, &r0, &r1)?;
        let s = subtract(f, &s0, &multiply(f, &quotient, &s1)?)?;
        r0 = r1;
        r1 = remainder;
        s0 = s1;
        s1 = s;
    }
    monic(f, &multiply(f, &s1, a)?)
}

/// The adjoint `Σ (-D)ⁱ aᵢ`. Taking it reverses products, so its right
/// factors are the adjoints of the left factors.
pub fn adjoint<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let mut sum = Operator::new(f, Vec::new());
    for (power, c) in a.coefficients.iter().enumerate() {
        let mut term = Operator::scalar(f, c.clone());
        for _ in 0..power {
            term = scale(f, &differentiate(f, &term)?, &f.integer(-1)?)?;
        }
        sum = add(f, &sum, &term)?;
    }
    Ok(sum)
}

/// `exp(-∫ w) · a · exp(∫ w) = Σ aᵢ (D + w)ⁱ`: with `y = exp(∫ w) z`,
/// `a y = 0` is this operator at `z`.
pub fn twist<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    w: &Fraction<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let step = Operator::new(f, vec![w.clone(), f.one()]);
    let mut raised = Operator::scalar(f, f.one());
    let mut sum = Operator::new(f, Vec::new());
    for (power, c) in a.coefficients.iter().enumerate() {
        f.check()?;
        if power > 0 {
            raised = multiply(f, &step, &raised)?;
        }
        sum = add(f, &sum, &scale(f, &raised, c)?)?;
    }
    Ok(sum)
}

/// `a` applied to the rational function `y`.
pub fn apply<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
    y: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let mut sum = f.zero();
    let mut derivative = y.clone();
    for (power, c) in a.coefficients.iter().enumerate() {
        if power > 0 {
            derivative = f.derivative(&derivative)?;
        }
        sum = f.add(&sum, &f.multiply(c, &derivative)?)?;
    }
    Ok(sum)
}

/// The coefficients with their denominators cleared and common factors
/// removed, and the function `m` with `m · a` equal to them.
pub type Cleared<E> = (Vec<Polynomial<E>>, Fraction<E>);

pub fn clear_denominators<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Operator<K::Element>,
) -> Result<Cleared<K::Element>, Error> {
    let k = f.constants;
    let mut common = Polynomial::constant(k, k.one());
    for c in &a.coefficients {
        common = polynomial::least_common_multiple(k, &common, &c.denominator)?;
    }
    let mut cleared = Vec::with_capacity(a.coefficients.len());
    let mut content = Polynomial::zero();
    for c in &a.coefficients {
        let (scale, _) = polynomial::divide_with_remainder(k, &common, &c.denominator)?;
        let entry = polynomial::multiply(k, &c.numerator, &scale)?;
        content = polynomial::gcd(k, &content, &entry)?;
        cleared.push(entry);
    }
    if content.degree_or_zero() > 0 {
        for entry in &mut cleared {
            *entry = polynomial::divide_with_remainder(k, entry, &content)?.0;
        }
    } else {
        content = Polynomial::constant(k, k.one());
    }
    Ok((cleared, f.fraction(&common, &content)?))
}
