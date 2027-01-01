//! Symmetric powers: the operators and systems of the products of
//! solutions.

use verin_kernel::Error;

use super::{Operator, add, monic, scale};
use crate::field::{Field, Fraction, FunctionField};
use crate::rational_system::RationalMatrix;

/// The symmetric square of `z'' = r z`, `D³ - 4 r D - 2 r'`: its solutions
/// are spanned by the products of two solutions.
pub fn symmetric_square<K: Field>(
    f: &FunctionField<'_, K>,
    r: &Fraction<K::Element>,
) -> Result<Operator<K::Element>, Error> {
    let k = f.constants;
    Ok(Operator::new(
        f,
        vec![
            f.scale(&f.derivative(r)?, &k.integer(-2)?)?,
            f.scale(r, &k.integer(-4)?)?,
            f.zero(),
            f.one(),
        ],
    ))
}

/// The symmetric power of `D² + p D + q`: of order `power + 1`, its
/// solutions spanned by the products of `power` solutions.
///
/// M. Bronstein, T. Mulders, J.-A. Weil, On symmetric powers of
/// differential operators, ISSAC 1997, 156-163: with `L₀ = 1`, `L₁ = D`, and
/// `Lᵢ₊₁ = (D + i p) Lᵢ + i (m - i + 1) q Lᵢ₋₁`, it is `Lₘ₊₁`.
pub fn symmetric_power<K: Field>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
    power: usize,
) -> Result<Operator<K::Element>, Error> {
    if operator.order() != 2 {
        return Err(crate::internal(
            "the symmetric power operator is written for order two",
        ));
    }
    let operator = monic(f, operator)?;
    let p = operator.coefficient(f, 1);
    let q = operator.coefficient(f, 0);
    let k = f.constants;
    let mut last = Operator::scalar(f, f.one());
    let mut current = Operator::new(f, vec![f.zero(), f.one()]);
    for i in 1..=power {
        f.check()?;
        let drift = scale(f, &current, &f.scale(&p, &k.integer(i as i64)?)?)?;
        let weight = k.integer((i * (power - i + 1)) as i64)?;
        let back = scale(f, &last, &f.scale(&q, &weight)?)?;
        let next = add(
            f,
            &super::differentiate(f, &current)?,
            &add(f, &drift, &back)?,
        )?;
        last = current;
        current = next;
    }
    Ok(current)
}

/// The `M = D² + p D + q` whose symmetric square is `operator`, of order
/// three, if there is one: every solution of `operator` is then a sum of
/// products of two solutions of `M`.
///
/// `M²` in this sense is `D³ + 3 p D² + (2 p² + p' + 4 q) D + 4 p q + 2 q'`,
/// so that `p` and `q` are forced and the last coefficient is the test.
///
/// M. F. Singer, Solving homogeneous linear differential equations in terms
/// of second order linear differential equations, Amer. J. Math. 107
/// (1985), 663-696.
pub fn symmetric_square_root<K: Field>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<Option<Operator<K::Element>>, Error> {
    if operator.order() != 3 {
        return Ok(None);
    }
    let k = f.constants;
    let operator = monic(f, operator)?;
    let p = f.scale(&operator.coefficient(f, 2), &k.ratio(1, 3)?)?;
    let known = f.add(
        &f.scale(&f.multiply(&p, &p)?, &k.integer(2)?)?,
        &f.derivative(&p)?,
    )?;
    let q = f.scale(
        &f.subtract(&operator.coefficient(f, 1), &known)?,
        &k.ratio(1, 4)?,
    )?;
    let root = Operator::new(f, vec![q, p, f.one()]);
    Ok((symmetric_power(f, &root, 2)? == operator).then_some(root))
}

/// The matrix of `Y' = A Y` for `Y = (y, y', …)`.
pub fn companion<K: Field>(
    f: &FunctionField<'_, K>,
    operator: &Operator<K::Element>,
) -> Result<RationalMatrix<K::Element>, Error> {
    let order = operator.order();
    let operator = monic(f, operator)?;
    let mut matrix = vec![vec![f.zero(); order]; order];
    for (index, row) in matrix.iter_mut().enumerate() {
        if index + 1 < order {
            row[index + 1] = f.one();
        } else {
            for (column, slot) in row.iter_mut().enumerate() {
                *slot = f.negate(&operator.coefficient(f, column))?;
            }
        }
    }
    Ok(matrix)
}

/// A system made from the products of solutions, and what its components
/// are.
#[derive(Clone, Debug)]
pub struct InducedSystem<E> {
    pub matrix: RationalMatrix<E>,
    /// For an exterior power the increasing row numbers of each minor; for
    /// a symmetric power the exponents of `y, y', …` in each monomial.
    pub labels: Vec<Vec<usize>>,
}

impl<E> InducedSystem<E> {
    pub fn position(&self, label: &[usize]) -> Option<usize> {
        self.labels.iter().position(|known| known == label)
    }
}

/// The most components of an induced system.
const COMPONENTS: usize = 30;

/// The increasing sequences of `count` numbers below `size`.
pub(super) fn subsets(size: usize, count: usize) -> Vec<Vec<usize>> {
    if count == 0 {
        return vec![Vec::new()];
    }
    let mut all = Vec::new();
    for last in count - 1..size {
        for mut shorter in subsets(last, count - 1) {
            shorter.push(last);
            all.push(shorter);
        }
    }
    all
}

/// `n` over `k`, or `None` above [`COMPONENTS`].
fn binomial(n: usize, k: usize) -> Option<usize> {
    let mut value: usize = 1;
    for index in 0..k {
        value = value.checked_mul(n.checked_sub(index)?)? / (index + 1);
        if value > COMPONENTS * COMPONENTS {
            return None;
        }
    }
    (value <= COMPONENTS).then_some(value)
}

/// The system of the minors of `count` rows of the Wronskian matrix of
/// `count` solutions; `None` when it is too large.
pub fn exterior_power<K: Field>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    count: usize,
) -> Result<Option<InducedSystem<K::Element>>, Error> {
    let size = a.len();
    if count == 0 || count > size || binomial(size, count.min(size - count)).is_none() {
        return Ok(None);
    }
    let labels = subsets(size, count);
    let mut matrix = vec![vec![f.zero(); labels.len()]; labels.len()];
    for (index, label) in labels.iter().enumerate() {
        f.check()?;
        // The derivative of a minor replaces one row after the other.
        for (place, &row) in label.iter().enumerate() {
            for (other, entry) in a[row].iter().enumerate() {
                if f.is_zero(entry) || (other != row && label.contains(&other)) {
                    continue;
                }
                let mut changed = label.clone();
                changed[place] = other;
                let sign = sort_sign(&mut changed);
                let Some(column) = labels.iter().position(|known| *known == changed) else {
                    return Err(crate::internal("a minor is missing"));
                };
                let entry = if sign {
                    f.negate(entry)?
                } else {
                    entry.clone()
                };
                matrix[index][column] = f.add(&matrix[index][column], &entry)?;
            }
        }
    }
    Ok(Some(InducedSystem { matrix, labels }))
}

/// Sorts distinct numbers and returns whether the permutation is odd.
pub(super) fn sort_sign(label: &mut [usize]) -> bool {
    let mut odd = false;
    for end in 1..label.len() {
        let mut index = end;
        while index > 0 && label[index - 1] > label[index] {
            label.swap(index - 1, index);
            odd = !odd;
            index -= 1;
        }
    }
    odd
}

/// The sequences of `size` exponents with the sum `total`.
fn monomials(size: usize, total: usize) -> Vec<Vec<usize>> {
    if size == 0 {
        return if total == 0 {
            vec![Vec::new()]
        } else {
            Vec::new()
        };
    }
    let mut all = Vec::new();
    for first in (0..=total).rev() {
        for rest in monomials(size - 1, total - first) {
            let mut label = vec![first];
            label.extend(rest);
            all.push(label);
        }
    }
    all
}

/// The system of the monomials of degree `degree` in the components of a
/// solution; `None` when it is too large.
///
/// Its solutions are spanned by the symmetric products of `degree`
/// solutions: the component `α` of that of `Y₁, …, Yₘ` is the mean of
/// `Πⱼ Yⱼ[iⱼ]` over the orders of the indices that `α` counts.
pub fn symmetric_power_system<K: Field>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    degree: usize,
) -> Result<Option<InducedSystem<K::Element>>, Error> {
    let size = a.len();
    if size == 0 || degree == 0 || binomial(size + degree - 1, degree.min(size - 1)).is_none() {
        return Ok(None);
    }
    let k = f.constants;
    let labels = monomials(size, degree);
    let mut matrix = vec![vec![f.zero(); labels.len()]; labels.len()];
    for (index, label) in labels.iter().enumerate() {
        f.check()?;
        for (row, &exponent) in label.iter().enumerate() {
            if exponent == 0 {
                continue;
            }
            let times = k.integer(exponent as i64)?;
            for (other, entry) in a[row].iter().enumerate() {
                if f.is_zero(entry) {
                    continue;
                }
                let mut changed = label.clone();
                changed[row] -= 1;
                changed[other] += 1;
                let Some(column) = labels.iter().position(|known| *known == changed) else {
                    return Err(crate::internal("a monomial is missing"));
                };
                let entry = f.scale(entry, &times)?;
                matrix[index][column] = f.add(&matrix[index][column], &entry)?;
            }
        }
    }
    Ok(Some(InducedSystem { matrix, labels }))
}
