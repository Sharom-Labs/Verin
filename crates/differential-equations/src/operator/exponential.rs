//! The solutions of `L y = 0` with a rational logarithmic derivative: the
//! right factors `D - y'/y` of order one.
//!
//! Such a solution is `exp(∫ w) P` with `w` collected from one local
//! exponent at each singular point, and a polynomial `P` whose degree the
//! exponent at infinity bounds. Conjugate points share one choice: a
//! solution over the field of constants looks the same at all of them.

use verin_kernel::Error;

use super::local::{Exponent, Singularities, singular_points};
use super::polynomial_solutions::DEGREE;
use super::{Operator, polynomial_solutions, twist};
use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField};
use crate::polynomial::{self, Polynomial};

/// The most combinations of local exponents tried.
const COMBINATIONS: usize = 20_000;

/// The solutions `exp(∫ w) P` for one `w`.
#[derive(Clone, Debug)]
pub struct ExponentialSpace<E> {
    pub logarithmic_derivative: Fraction<E>,
    /// A basis of the polynomials `P`.
    pub polynomials: Vec<Polynomial<E>>,
}

#[derive(Clone, Debug)]
pub struct ExponentialSolutions<E> {
    pub spaces: Vec<ExponentialSpace<E>>,
    /// The spaces hold every such solution over the field of constants.
    pub complete: bool,
    /// There is none over any larger field of constants either: every
    /// exponent was in the field, and no conjugate points could differ.
    pub complete_over_extensions: bool,
}

impl<E: Clone + PartialEq + std::fmt::Debug> ExponentialSpace<E> {
    /// The logarithmic derivatives `w + P'/P` of the basis.
    pub fn logarithmic_derivatives<K: Field<Element = E>>(
        &self,
        f: &FunctionField<'_, K>,
    ) -> Result<Vec<Fraction<E>>, Error> {
        self.polynomials
            .iter()
            .map(|p| {
                let slope = f.logarithmic_derivative(&f.polynomial(p))?;
                f.add(&self.logarithmic_derivative, &slope)
            })
            .collect()
    }
}

impl<E> ExponentialSolutions<E> {
    /// The dimension of the span of the solutions.
    pub fn dimension(&self) -> usize {
        self.spaces
            .iter()
            .map(|space| space.polynomials.len())
            .sum()
    }
}

/// Keeps the least exponent of each class modulo integers: the polynomial
/// factor makes up for the rest.
fn representatives<K: ConstantField>(
    k: &K,
    exponents: &[Exponent<K::Element>],
) -> Result<Vec<Exponent<K::Element>>, Error> {
    let mut kept: Vec<Exponent<K::Element>> = Vec::new();
    for exponent in exponents {
        let mut known = false;
        for other in &mut kept {
            if other.irregular != exponent.irregular {
                continue;
            }
            let gap = k.subtract(&exponent.power, &other.power)?;
            if let Some(gap) = k.integer_value(&gap) {
                known = true;
                if gap < 0 {
                    *other = exponent.clone();
                }
                break;
            }
        }
        if !known {
            kept.push(exponent.clone());
        }
    }
    Ok(kept)
}

/// What one choice at the conjugate roots `t` of a factor adds.
struct Part<E> {
    /// `Σₜ (Σⱼ cⱼ(t)/(x - t)ʲ⁺¹ + e(t)/(x - t))`.
    logarithmic_derivative: Fraction<E>,
    /// `Σₜ e(t)`.
    degree: E,
}

/// `Σₜ c(t)/(x - t)^(order + 1)`, the derivative of order `order` of
/// `Σₜ c(t)/(x - t)` times `(-1)^order/order!`.
pub(crate) fn pole_part<K: ConstantField>(
    f: &FunctionField<'_, K>,
    extension: &ExtensionField<'_, K>,
    c: &Polynomial<K::Element>,
    order: usize,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let mut sum = extension.sum_over_conjugates(c)?;
    for step in 1..=order {
        sum = f.scale(&f.derivative(&sum)?, &k.ratio(-1, step as i64)?)?;
    }
    Ok(sum)
}

fn finite_part<K: ConstantField>(
    f: &FunctionField<'_, K>,
    extension: &ExtensionField<'_, K>,
    exponent: &Exponent<Polynomial<K::Element>>,
) -> Result<Part<K::Element>, Error> {
    let mut sum = extension.sum_over_conjugates(&exponent.power)?;
    for (index, c) in exponent.irregular.iter().enumerate() {
        if !c.is_zero() {
            sum = f.add(&sum, &pole_part(f, extension, c, index + 1)?)?;
        }
    }
    Ok(Part {
        logarithmic_derivative: sum,
        degree: extension.trace(&exponent.power)?,
    })
}

/// At infinity `y'/y = -(1/x)(Σ cⱼ xʲ + e)`: the polynomial part, and `-e`,
/// the degree of the solution without it.
fn infinite_part<K: ConstantField>(
    f: &FunctionField<'_, K>,
    exponent: &Exponent<K::Element>,
) -> Result<Part<K::Element>, Error> {
    let k = f.constants;
    let coefficients = exponent
        .irregular
        .iter()
        .map(|c| k.negate(c))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Part {
        logarithmic_derivative: f.polynomial(&Polynomial::new(k, coefficients)),
        degree: k.negate(&exponent.power)?,
    })
}

/// Counts through every choice of one index below each of `sizes`.
/// Returns whether there is a next one.
pub(crate) fn next_choice(choice: &mut [usize], sizes: &[usize]) -> bool {
    for (index, size) in choice.iter_mut().zip(sizes) {
        *index += 1;
        if *index < *size {
            return true;
        }
        *index = 0;
    }
    false
}

/// The solutions with a rational logarithmic derivative.
pub fn exponential_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<ExponentialSolutions<K::Element>, Error> {
    solutions_with_exponents(f, operator, &singular_points(f, operator)?)
}

/// The solutions whose behavior at each singular point is one of those
/// listed in `singularities`.
pub fn solutions_with_exponents<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    singularities: &Singularities<K::Element>,
) -> Result<ExponentialSolutions<K::Element>, Error> {
    let mut spaces: Vec<ExponentialSpace<K::Element>> = Vec::new();
    let mut within_limit = true;
    let mut dimension = 0;
    let covered = search_exponents(f, singularities, |w, degree| {
        within_limit &= degree <= DEGREE;
        let inner = twist(f, operator, w)?;
        let solutions = polynomial_solutions(f, &inner, &[], Some(degree))?;
        let polynomials: Vec<_> = solutions.basis.into_iter().map(|(p, _)| p).collect();
        if !polynomials.is_empty() {
            dimension += polynomials.len();
            spaces.push(ExponentialSpace {
                logarithmic_derivative: w.clone(),
                polynomials,
            });
        }
        Ok(dimension < operator.order())
    })?;
    // As many as the order are all of them, whatever was left out.
    let all = dimension >= operator.order();
    let complete = all || (covered.complete && within_limit);
    Ok(ExponentialSolutions {
        spaces,
        complete,
        complete_over_extensions: all || (complete && covered.complete_over_extensions),
    })
}

/// What [`search_exponents`] went through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Covered {
    /// Every choice of exponents in the field of constants.
    pub complete: bool,
    /// Also every one over a larger field of constants.
    pub complete_over_extensions: bool,
}

/// Calls `visit(w, n)` for every choice of one local exponent at each
/// singular point for which `exp(∫ w) P` with a polynomial `P` of degree
/// at most `n ≥ 0` can have these exponents. `visit` returns whether to go
/// on; where it stops, the choices count as covered.
///
/// Exponents that differ by integers are one choice, the least of them.
pub(crate) fn search_exponents<K: ConstantField>(
    f: &FunctionField<'_, K>,
    singularities: &Singularities<K::Element>,
    mut visit: impl FnMut(&Fraction<K::Element>, i64) -> Result<bool, Error>,
) -> Result<Covered, Error> {
    let k = f.constants;
    let mut over_extensions = !singularities.infinity.outside_field;
    let mut places: Vec<Vec<Part<K::Element>>> = Vec::new();
    for point in &singularities.finite {
        let extension = ExtensionField::new(k, &point.factor)?;
        let exponents = representatives(&extension, &point.local.exponents)?;
        over_extensions &= !point.local.outside_field
            && (point.factor.degree() == Some(1) || exponents.len() <= 1);
        places.push(
            exponents
                .iter()
                .map(|exponent| finite_part(f, &extension, exponent))
                .collect::<Result<_, _>>()?,
        );
    }
    places.push(
        representatives(k, &singularities.infinity.exponents)?
            .iter()
            .map(|exponent| infinite_part(f, exponent))
            .collect::<Result<_, _>>()?,
    );

    let sizes: Vec<usize> = places.iter().map(Vec::len).collect();
    let covered = Covered {
        complete: true,
        complete_over_extensions: over_extensions,
    };
    if sizes.contains(&0) {
        return Ok(covered);
    }
    let count = sizes
        .iter()
        .try_fold(1usize, |product, size| product.checked_mul(*size));
    if count.is_none_or(|count| count > COMBINATIONS) {
        return Ok(Covered {
            complete: false,
            complete_over_extensions: false,
        });
    }
    let mut choice = vec![0; sizes.len()];
    loop {
        f.check()?;
        let chosen: Vec<&Part<K::Element>> = choice
            .iter()
            .zip(&places)
            .map(|(index, parts)| &parts[*index])
            .collect();
        if let Some((w, degree)) = combined(f, &chosen)?
            && !visit(&w, degree)?
        {
            break;
        }
        if !next_choice(&mut choice, &sizes) {
            break;
        }
    }
    Ok(covered)
}

/// The logarithmic derivative and the degree of the polynomial factor.
type Combined<E> = Option<(Fraction<E>, i64)>;

/// `w` and the degree of the polynomial for one choice of local exponents,
/// the last one that at infinity; `None` when the degree is not a natural
/// number.
fn combined<K: ConstantField>(
    f: &FunctionField<'_, K>,
    chosen: &[&Part<K::Element>],
) -> Result<Combined<K::Element>, Error> {
    let k = f.constants;
    let Some((infinity, finite)) = chosen.split_last() else {
        return Ok(None);
    };
    let mut degree = infinity.degree.clone();
    for part in finite {
        degree = k.subtract(&degree, &part.degree)?;
    }
    let Some(degree) = k.integer_value(&degree).filter(|degree| *degree >= 0) else {
        return Ok(None);
    };
    let mut w = infinity.logarithmic_derivative.clone();
    for part in finite {
        w = f.add(&w, &part.logarithmic_derivative)?;
    }
    Ok(Some((w, degree)))
}

/// `w` split for writing down `exp(∫ w)`.
#[derive(Clone, Debug)]
pub struct IntegratedParts<E> {
    /// The rational part of `∫ w`.
    pub rational: Fraction<E>,
    /// `∫ w` also has `c log(p)` for each `(p, c)`, `p` irreducible.
    pub logarithms: Vec<(Polynomial<E>, E)>,
    /// What is left of `w`, when a residue is not in the field.
    pub rest: Fraction<E>,
}

/// Splits `∫ w` into a rational part, logarithms with constant
/// coefficients in the field, and the integral of the rest, by Mack's
/// linear form of Hermite's reduction.
///
/// M. Bronstein, Symbolic Integration I, 2nd edition, 2005, section 2.2.
pub fn integrate_logarithmic_derivative<K: ConstantField>(
    f: &FunctionField<'_, K>,
    w: &Fraction<K::Element>,
) -> Result<IntegratedParts<K::Element>, Error> {
    let k = f.constants;
    let (whole, mut above) = polynomial::divide_with_remainder(k, &w.numerator, &w.denominator)?;
    let mut rational = f.polynomial(&polynomial::antiderivative(k, &whole)?);
    let d = &w.denominator;
    let mut repeated = polynomial::gcd(k, d, &polynomial::derivative(k, d)?)?;
    let (simple, _) = polynomial::divide_with_remainder(k, d, &repeated)?;
    while repeated.degree_or_zero() > 0 {
        f.check()?;
        let slope = polynomial::derivative(k, &repeated)?;
        let next = polynomial::gcd(k, &repeated, &slope)?;
        let (layer, _) = polynomial::divide_with_remainder(k, &repeated, &next)?;
        // b (-simple repeated'/repeated) + c layer = above
        let product = polynomial::multiply(k, &simple, &slope)?;
        let (weight, _) = polynomial::divide_with_remainder(k, &product, &repeated)?;
        let weight = polynomial::negate(k, &weight)?;
        let (inverse, _) = polynomial::half_extended_gcd(k, &weight, &layer)?;
        let product = polynomial::multiply(k, &above, &inverse)?;
        let (_, b) = polynomial::divide_with_remainder(k, &product, &layer)?;
        let rest = polynomial::subtract(k, &above, &polynomial::multiply(k, &b, &weight)?)?;
        let (c, _) = polynomial::divide_with_remainder(k, &rest, &layer)?;
        let (cofactor, _) = polynomial::divide_with_remainder(k, &simple, &layer)?;
        let slope = polynomial::multiply(k, &polynomial::derivative(k, &b)?, &cofactor)?;
        above = polynomial::subtract(k, &c, &slope)?;
        rational = f.add(&rational, &f.fraction(&b, &repeated)?)?;
        repeated = next;
    }
    let mut logarithms = Vec::new();
    let mut rest = f.zero();
    let left = f.fraction(&above, &simple)?;
    let (whole, _) = polynomial::divide_with_remainder(k, &left.numerator, &left.denominator)?;
    if !whole.is_zero() {
        return Err(crate::internal("the reduction left a polynomial part"));
    }
    for (factor, _) in k.factor(&left.denominator)? {
        let extension = ExtensionField::new(k, &factor)?;
        // The residue at the roots of the factor, modulo it.
        let (cofactor, _) = polynomial::divide_with_remainder(k, &left.denominator, &factor)?;
        let below = polynomial::multiply(k, &cofactor, &polynomial::derivative(k, &factor)?)?;
        let (_, below) = polynomial::divide_with_remainder(k, &below, &factor)?;
        let (_, residue) = polynomial::divide_with_remainder(k, &left.numerator, &factor)?;
        let residue = extension.divide(&residue, &below)?;
        if residue.degree_or_zero() == 0 {
            logarithms.push((factor, residue.coefficient(k, 0)));
        } else {
            rest = f.add(&rest, &extension.sum_over_conjugates(&residue)?)?;
        }
    }
    Ok(IntegratedParts {
        rational,
        logarithms,
        rest,
    })
}
