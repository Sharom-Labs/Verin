//! Hermite reduction with an integral basis (Trager 1984, chapter 4;
//! Bronstein 1998, section 2): `f = D g + h`, where `h` times a square-free
//! polynomial is integral, so the differential `h dx` has at most simple
//! poles at the finite places.

use crate::derivation::{BasisDerivatives, Derivation};
use crate::error::{Error, Result};
use crate::field::Field;
use crate::function_field::{Element, FunctionField};
use crate::lattice;
use crate::linear;
use crate::polynomial::{self, Polynomial};

pub struct Reduction<E> {
    /// `g`. Each coordinate is a proper fraction, which makes `g` unique:
    /// the difference of two choices is an integral element with proper
    /// coordinates.
    pub rational: Element<E>,
    /// `h`.
    pub remaining: Element<E>,
}

/// Reduces `integrand`. The derivation must be normal at the denominator's
/// multiple factors: for such a square-free `v`, `gcd(v, D v) = 1`. For
/// `d/dx` that is always so; over a tower the caller first separates the
/// factors that divide their derivative (`t` of an exponential `t`).
///
/// Write `f = Σ Aᵢ bᵢ / (U V^m)` with `m > 1`, `V` square-free, `U` and `V`
/// without a common factor, and the denominator `E` of the basis'
/// derivatives dividing `U V`. Subtracting `D (Σ Bᵢ bᵢ / V^(m−1))` lowers
/// `m` by one exactly when
/// `Σⱼ (U V Mⱼᵢ/E) Bⱼ − (m − 1) U (D V) Bᵢ ≡ Aᵢ (mod V)`. Trager proves that
/// for an integral basis this system has exactly one solution modulo `V`.
pub fn reduce<K: Field>(
    field: &FunctionField<K>,
    derivatives: &BasisDerivatives<K::Element>,
    derivation: &impl Derivation<K>,
    integrand: &Element<K::Element>,
) -> Result<Reduction<K::Element>> {
    let k = field.constants();
    let size = field.degree();
    let mut denominator =
        polynomial::least_common_multiple(k, &integrand.denominator, &derivatives.denominator)?;
    let missing = polynomial::divide_exact(k, &denominator, &integrand.denominator)?;
    let mut numerators = Vec::with_capacity(size);
    for entry in &integrand.numerators {
        numerators.push(polynomial::multiply(k, entry, &missing)?);
    }
    let mut rational = field.element(field.zero_coordinates(), Polynomial::one(k))?;
    let factors = polynomial::square_free(k, &denominator)?;
    for (index, v) in factors.iter().enumerate().skip(1) {
        if v.is_constant() {
            continue;
        }
        let multiplicity = index + 1;
        let u = polynomial::divide_exact(k, &denominator, &polynomial::power(k, v, multiplicity)?)?;
        let uv = polynomial::multiply(k, &u, v)?;
        let scale = polynomial::divide_exact(k, &uv, &derivatives.denominator)?;
        let u_derivative = polynomial::multiply(k, &u, &derivation.apply(k, v)?)?;
        // `connection[i][j]` is U V times the coefficient of bᵢ in D bⱼ.
        let mut connection = vec![Vec::with_capacity(size); size];
        for of_basis in &derivatives.numerators {
            for (row, entry) in connection.iter_mut().zip(of_basis) {
                row.push(polynomial::multiply(k, entry, &scale)?);
            }
        }
        for order in (1..multiplicity).rev() {
            k.run().check()?;
            let order_value = k.integer(
                i64::try_from(order).map_err(|_| Error::Internal("a pole order overflowed"))?,
            )?;
            let pole_term = polynomial::scale(k, &u_derivative, &order_value)?;
            let mut system = connection.clone();
            for (i, row) in system.iter_mut().enumerate() {
                row[i] = polynomial::subtract(k, &row[i], &pole_term)?;
            }
            let solution = solve_modulo(k, &system, &numerators, v)?;
            let mut next = Vec::with_capacity(size);
            for ((row, top), own) in system.iter().zip(&numerators).zip(&solution) {
                let mut rest = top.clone();
                for (entry, unknown) in row.iter().zip(&solution) {
                    let term = polynomial::multiply(k, entry, unknown)?;
                    rest = polynomial::subtract(k, &rest, &term)?;
                }
                let rest = polynomial::divide_exact(k, &rest, v)?;
                let moved = polynomial::multiply(k, &u, &derivation.apply(k, own)?)?;
                next.push(polynomial::subtract(k, &rest, &moved)?);
            }
            numerators = next;
            let part = field.element(solution, polynomial::power(k, v, order)?)?;
            rational = field.add(&rational, &part)?;
        }
        denominator = uv;
    }
    Ok(Reduction {
        rational,
        remaining: field.element(numerators, denominator)?,
    })
}

/// The solution of `rows · z ≡ right` modulo a square-free `modulus`, with
/// entries of smaller degree.
fn solve_modulo<K: Field>(
    k: &K,
    rows: &[Vec<Polynomial<K::Element>>],
    right: &[Polynomial<K::Element>],
    modulus: &Polynomial<K::Element>,
) -> Result<Vec<Polynomial<K::Element>>> {
    const SINGULAR: Error =
        Error::Internal("a Hermite step is singular: the basis is not an integral basis");
    let mut reduced = Vec::with_capacity(rows.len());
    for row in rows {
        reduced.push(lattice::reduce(k, row, modulus)?);
    }
    let right = lattice::reduce(k, right, modulus)?;
    let found = linear::solve(k, &reduced, &right)?.ok_or(SINGULAR)?;
    let inverse = match polynomial::inverse_modulo(k, &found.determinant, modulus) {
        Ok(inverse) => inverse,
        Err(Error::NotInvertible) => return Err(SINGULAR),
        Err(error) => return Err(error),
    };
    let mut solution = Vec::with_capacity(found.solution.len());
    for entry in &found.solution {
        let value = polynomial::multiply(k, entry, &inverse)?;
        solution.push(polynomial::remainder(k, &value, modulus)?);
    }
    Ok(solution)
}
