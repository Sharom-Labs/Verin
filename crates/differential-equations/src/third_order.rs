//! Linear equations of order three with rational coefficients: the
//! Liouvillian solutions, or the proof that only zero is one.
//!
//! M. F. Singer and F. Ulmer, Liouvillian and algebraic solutions of second
//! and third order linear differential equations, J. Symbolic Computation
//! 16 (1993), 37-73, and Galois groups of second and third order linear
//! differential equations, the same volume, 9-36. For an operator `L`
//! without factors over any field of constants, one of these holds:
//!
//! 1. the group is imprimitive: it permutes three lines, and the product
//!    of the three solutions on them is exponential. Each `y'/y` has degree
//!    three, and its polynomial is read off the product;
//! 2. the group is primitive and finite modulo scalars: every solution is
//!    algebraic over an exponential. Up to scalars it is one of `A₅`, the
//!    group of order 168, `A₆`, and the Hessian group with two subgroups,
//!    which have semi-invariants of degree 2, 4, 6, and 6;
//! 3. no solution but zero is Liouvillian.
//!
//! A power of a semi-invariant is one, so that without any of degree four
//! or six only the third case is left. Semi-invariants of degree `m` are the
//! hyperexponential solutions of the symmetric power system.

use verin_kernel::Error;

use crate::field::{ConstantField, Field, Fraction, FunctionField};
use crate::operator::{
    Operator, adjoint, companion, exponential_solutions, monic, symmetric_power_system,
    symmetric_square_root,
};
use crate::polynomial::{self, Polynomial};
use crate::rational_system::hyperexponential_solutions;

#[derive(Clone, Debug)]
pub enum ThirdOrder<E> {
    /// It has a factor of order one on the right or on the left: see
    /// [`crate::operator::factor`].
    Reducible,
    /// Every root `u` of this square-free polynomial (constant term first)
    /// is `y'/y` for a solution `y`, which [`satisfies_riccati`] proves. It
    /// has degree three.
    Imprimitive {
        logarithmic_derivative: Polynomial<Fraction<E>>,
    },
    /// The solutions are the products of two solutions of this operator of
    /// order two, and it has no exponential one.
    SymmetricSquare(Operator<E>),
    /// Only zero, over every field of constants.
    NoneExists,
    /// Not decided, with what stands in the way.
    Open(Obstacle),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obstacle {
    /// A limit was passed.
    Limit,
    /// Solutions over a larger field of constants were not excluded.
    LargerConstants,
    /// There is a semi-invariant of this degree. The solutions can be
    /// algebraic over an exponential, or not be Liouvillian at all.
    SemiInvariant(usize),
}

pub fn liouvillian_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<ThirdOrder<K::Element>, Error> {
    if operator.order() != 3 {
        return Err(crate::internal("the criterion is for order three"));
    }
    let operator = monic(f, operator)?;
    let own = exponential_solutions(f, &operator)?;
    if own.dimension() > 0 {
        return Ok(ThirdOrder::Reducible);
    }
    let other = exponential_solutions(f, &adjoint(f, &operator)?)?;
    if other.dimension() > 0 {
        return Ok(ThirdOrder::Reducible);
    }
    if let Some(root) = symmetric_square_root(f, &operator)? {
        return Ok(ThirdOrder::SymmetricSquare(root));
    }
    let matrix = companion(f, &operator)?;
    let mut obstacle = None;
    if !own.complete || !other.complete {
        obstacle = Some(Obstacle::Limit);
    } else if !own.complete_over_extensions || !other.complete_over_extensions {
        obstacle = Some(Obstacle::LargerConstants);
    }
    for degree in [3, 4, 6] {
        let Some(system) = symmetric_power_system(f, &matrix, degree)? else {
            obstacle = obstacle.or(Some(Obstacle::Limit));
            continue;
        };
        let found = hyperexponential_solutions(f, &system.matrix)?;
        if degree == 3 {
            for space in &found.spaces {
                for vector in &space.vectors {
                    let p = slopes(f, &system.labels, vector, degree)?;
                    if let Some(p) = p
                        && satisfies_riccati(f, &p, &operator)?
                    {
                        return Ok(ThirdOrder::Imprimitive {
                            logarithmic_derivative: p,
                        });
                    }
                }
            }
        }
        if found.dimension() > 0 {
            obstacle = Some(Obstacle::SemiInvariant(degree));
            break;
        }
        if degree == 3 {
            // Its square has degree six.
            continue;
        }
        if !found.complete {
            obstacle = obstacle.or(Some(Obstacle::Limit));
        } else if !found.complete_over_extensions {
            obstacle = obstacle.or(Some(Obstacle::LargerConstants));
        }
    }
    Ok(match obstacle {
        Some(obstacle) => ThirdOrder::Open(obstacle),
        None => ThirdOrder::NoneExists,
    })
}

/// The polynomial `Πⱼ (yⱼ' - u yⱼ)` in `u` for the product of solutions
/// `yⱼ` with these components, made monic and square-free; `None` when the
/// component of `Πⱼ yⱼ` is zero.
///
/// With `T_α` the component of the monomial `α`, a product of linear forms is
/// `Πⱼ (yⱼ Z₀ + yⱼ' Z₁) = Σₐ C(m, a) T₍ₐ, ₘ₋ₐ₎ Z₀ᵃ Z₁ᵐ⁻ᵃ`, here at
/// `Z₀ = -u`, `Z₁ = 1`.
fn slopes<K: Field>(
    f: &FunctionField<'_, K>,
    labels: &[Vec<usize>],
    vector: &[Polynomial<K::Element>],
    degree: usize,
) -> Result<Option<Polynomial<Fraction<K::Element>>>, Error> {
    let k = f.constants;
    let mut coefficients = Vec::with_capacity(degree + 1);
    let mut binomial: i64 = 1;
    for a in 0..=degree {
        let index = labels
            .iter()
            .position(|label| {
                label.first() == Some(&a)
                    && label.get(1) == Some(&(degree - a))
                    && label.iter().skip(2).all(|exponent| *exponent == 0)
            })
            .ok_or_else(|| crate::internal("a monomial is missing"))?;
        let signed = if a % 2 == 1 { -binomial } else { binomial };
        let value = polynomial::scale(k, &vector[index], &k.integer(signed)?)?;
        coefficients.push(f.polynomial(&value));
        binomial = binomial * (degree - a) as i64 / (a as i64 + 1);
    }
    if coefficients.last().is_none_or(|lead| f.is_zero(lead)) {
        return Ok(None);
    }
    let p = polynomial::monic(f, &Polynomial::new(f, coefficients))?;
    let repeated = polynomial::gcd(f, &p, &polynomial::derivative(f, &p)?)?;
    Ok(Some(polynomial::divide_with_remainder(f, &p, &repeated)?.0))
}

/// Whether `exp(∫ u)` solves `operator` for every root `u` of `p`.
///
/// For a square-free `p`, `u' = -∂p/∂x / ∂p/∂u` modulo `p`, and with
/// `A₀ = 1`, `Aᵢ₊₁ = Aᵢ' + u Aᵢ`, the derivative of order `i` of
/// `y = exp(∫ u)` is `Aᵢ y`. The claim is `Σ aᵢ Aᵢ = 0` modulo `p`: a check
/// by multiplication and division of polynomials, for an operator of any
/// order, that trusts nothing of the search.
pub fn satisfies_riccati<K: Field>(
    f: &FunctionField<'_, K>,
    p: &Polynomial<Fraction<K::Element>>,
    operator: &Operator<K::Element>,
) -> Result<bool, Error> {
    if p.degree_or_zero() == 0 {
        return Ok(false);
    }
    let modulo = |a: &Polynomial<Fraction<K::Element>>| -> Result<_, Error> {
        Ok(polynomial::divide_with_remainder(f, a, p)?.1)
    };
    let by_u = polynomial::derivative(f, p)?;
    let (inverse, common) = polynomial::half_extended_gcd(f, &by_u, p)?;
    if common.degree_or_zero() > 0 {
        return Ok(false);
    }
    let by_x = polynomial::map(f, f, p, |c| f.derivative(c))?;
    let speed = modulo(&polynomial::negate(
        f,
        &polynomial::multiply(f, &by_x, &inverse)?,
    )?)?;
    let u = modulo(&Polynomial::monomial(f, f.one(), 1))?;
    let mut power = Polynomial::constant(f, f.one());
    let mut sum = Polynomial::zero();
    for (index, a) in operator.coefficients().iter().enumerate() {
        f.check()?;
        if index > 0 {
            let in_x = polynomial::map(f, f, &power, |c| f.derivative(c))?;
            let in_u = polynomial::multiply(f, &polynomial::derivative(f, &power)?, &speed)?;
            let turned = polynomial::multiply(f, &power, &u)?;
            power = modulo(&polynomial::add(
                f,
                &polynomial::add(f, &in_x, &in_u)?,
                &turned,
            )?)?;
        }
        sum = polynomial::add(f, &sum, &polynomial::scale(f, &power, a)?)?;
    }
    Ok(modulo(&sum)?.is_zero())
}
