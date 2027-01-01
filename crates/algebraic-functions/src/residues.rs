//! The residues of a differential `H/D dx` with `H` integral and `D`
//! square-free, and the places where it has them.
//!
//! At a place `P` of ramification index `e` above a root of `D`,
//! `dx/(x − a) = e dt/t + …` for a local parameter `t`, so the residue is
//! `e · (H/D')(P)`. Write `ρ(P) = (H/D')(P)`. Then the divisor of the residue
//! value `ρ` is `δ_ρ = Σ e_P P` over the places with `ρ(P) = ρ`, and the
//! residue divisor of the differential is `Σ ρ δ_ρ`: the indices never have
//! to be computed.

use crate::error::Result;
use crate::field::{BaseField, Field};
use crate::function_field::{Element, FunctionField};
use crate::ideal::Ideal;
use crate::lattice::{self, Coordinates};
use crate::polynomial::{self, Polynomial};

/// The values `ρ(P)` above the roots of one factor of `D`.
#[derive(Clone, Debug)]
pub struct Poles<E> {
    /// A factor of `D`, monic.
    pub support: Polynomial<E>,
    /// The minimal polynomial over the constants of `H/D'` modulo
    /// `support`; its roots are the values `ρ(P)`. Monic.
    pub minimal_polynomial: Polynomial<E>,
}

/// The values above one factor of `D`.
///
/// `O/(support)` is an algebra of finite dimension over `K` whose
/// homomorphisms to the algebraic closure are the evaluations at the places
/// above `support`, so the roots of an element's minimal polynomial are its
/// values there. The minimal polynomial is the first linear relation among
/// the element's powers.
pub fn poles<K: Field>(
    field: &FunctionField<K>,
    differential: &Element<K::Element>,
    support: Polynomial<K::Element>,
) -> Result<Poles<K::Element>> {
    let k = field.constants();
    let slope = polynomial::derivative(k, differential.denominator())?;
    let inverse = polynomial::inverse_modulo(k, &slope, &support)?;
    let mut value = Vec::with_capacity(field.degree());
    for entry in differential.numerators() {
        value.push(polynomial::multiply(k, entry, &inverse)?);
    }
    let value = lattice::reduce(k, &value, &support)?;
    let width = support.degree_or_zero();
    let mut power = field.basis_coordinates(0);
    let mut rows: Vec<Row<K::Element>> = Vec::new();
    loop {
        k.run().check()?;
        let mut vector = Vec::with_capacity(field.degree() * width);
        for entry in &power {
            for index in 0..width {
                vector.push(entry.coefficient(k, index));
            }
        }
        // `relation` holds the vector as a combination of the powers.
        let mut relation = vec![k.zero(); rows.len()];
        relation.push(k.one());
        for row in &rows {
            let factor = vector[row.pivot].clone();
            if k.is_zero(&factor) {
                continue;
            }
            for (entry, other) in vector.iter_mut().zip(&row.vector) {
                *entry = k.subtract(entry, &k.multiply(&factor, other)?)?;
            }
            for (entry, other) in relation.iter_mut().zip(&row.relation) {
                *entry = k.subtract(entry, &k.multiply(&factor, other)?)?;
            }
        }
        let Some(pivot) = vector.iter().position(|entry| !k.is_zero(entry)) else {
            return Ok(Poles {
                support,
                minimal_polynomial: Polynomial::new(k, relation),
            });
        };
        let scale = k.inverse(&vector[pivot])?;
        for entry in vector.iter_mut().chain(relation.iter_mut()) {
            *entry = k.multiply(entry, &scale)?;
        }
        rows.push(Row {
            pivot,
            vector,
            relation,
        });
        let product = field.multiply_coordinates(&power, &value)?;
        power = lattice::reduce(k, &product, &support)?;
    }
}

/// A reduced power, with 1 at its pivot, as a combination of the powers.
struct Row<E> {
    pivot: usize,
    vector: Vec<E>,
    relation: Vec<E>,
}

/// The part of `δ_ρ` above `support`, a factor of `D`, as an ideal.
///
/// `(support, (H − ρ D')ⁿ)` has at a place `P` above `support` the order
/// `min (e_P, n · ord_P(H − ρ D'))`. That is `e_P` if `ρ(P) = ρ`, since
/// `e_P ≤ n`, and 0 otherwise.
pub fn residue_divisor<K: Field>(
    field: &FunctionField<K>,
    differential: &Element<K::Element>,
    support: &Polynomial<K::Element>,
    residue: &K::Element,
) -> Result<Ideal<K::Element>> {
    let k = field.constants();
    let slope = polynomial::derivative(k, differential.denominator())?;
    let mut value: Coordinates<K::Element> = differential.numerators().to_vec();
    value[0] = polynomial::subtract(k, &value[0], &polynomial::scale(k, &slope, residue)?)?;
    let value = lattice::reduce(k, &value, support)?;
    let mut power = value.clone();
    for _ in 1..field.degree() {
        let product = field.multiply_coordinates(&power, &value)?;
        power = lattice::reduce(k, &product, support)?;
    }
    field.ideal_modulo(support, &[power])
}

/// An irreducible factor of `D`, and the irreducible polynomials of the
/// nonzero residue values above it.
pub(crate) struct PolesByFactor<E> {
    pub(crate) support: Polynomial<E>,
    pub(crate) residues: Vec<Polynomial<E>>,
    /// Whether the residue is zero at one of the places.
    pub(crate) has_zero: bool,
}

/// The irreducible polynomials of the nonzero roots of `p`, which is not
/// zero.
pub(crate) fn nonzero_factors<K: BaseField>(
    k: &K,
    p: &Polynomial<K::Element>,
) -> Result<Vec<Polynomial<K::Element>>> {
    let mut factors = k.factor(p)?;
    factors.retain(|factor| !k.is_zero(&factor.coefficient(k, 0)));
    Ok(factors)
}

/// Whether the differential has no pole at all: all residues at finite
/// places are zero, its denominator is square-free, and it is regular at
/// infinity, which is unramified.
pub fn is_without_poles<K: Field>(
    field: &FunctionField<K>,
    differential: &Element<K::Element>,
) -> Result<bool> {
    let k = field.constants();
    if field
        .degree_at_infinity(differential)
        .is_some_and(|order| order > -2)
    {
        return Ok(false);
    }
    if differential.denominator().is_constant() {
        return Ok(true);
    }
    let support = polynomial::square_free_part(k, differential.denominator())?;
    if support.degree() != differential.denominator().degree() {
        return Ok(false);
    }
    // All values are zero exactly when `H/D'` is nilpotent modulo `D`.
    let found = poles(field, differential, support)?.minimal_polynomial;
    let lower = found.degree_or_zero();
    Ok((0..lower).all(|power| k.is_zero(&found.coefficient(k, power))))
}
