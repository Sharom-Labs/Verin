//! The solutions `exp(∫ w) P` of a system, `w` from one exponent at each
//! singular point, as for a scalar equation in
//! [`crate::operator::exponential_solutions`].

use verin_kernel::Error;

use super::RationalMatrix;
use super::local::exponents_of_system;
use crate::field::{ConstantField, ExtensionField, Field, Fraction, FunctionField};
use crate::linear_algebra;
use crate::operator::{FinitePoint, LocalExponents, Singularities, search_exponents};
use crate::polynomial::{self, Polynomial};

/// The most undetermined coefficients of one linear system.
const UNKNOWNS: usize = 800;
/// The largest matrix.
const SIZE: usize = 30;

/// The solutions `exp(∫ w) P` for one `w`.
#[derive(Clone, Debug)]
pub struct HyperexponentialSpace<E> {
    pub logarithmic_derivative: Fraction<E>,
    /// A basis of the vectors `P`.
    pub vectors: Vec<Vec<Polynomial<E>>>,
}

#[derive(Clone, Debug)]
pub struct SystemSolutions<E> {
    pub spaces: Vec<HyperexponentialSpace<E>>,
    /// The spaces hold every such solution over the field of constants.
    pub complete: bool,
    /// Nor is there another one over a larger field of constants.
    pub complete_over_extensions: bool,
}

impl<E> SystemSolutions<E> {
    pub fn dimension(&self) -> usize {
        self.spaces.iter().map(|space| space.vectors.len()).sum()
    }

    fn open() -> Self {
        SystemSolutions {
            spaces: Vec::new(),
            complete: false,
            complete_over_extensions: false,
        }
    }
}

/// `p(t + τ)` over the extension of `t`.
fn moved<K: ConstantField>(
    k: &K,
    extension: &ExtensionField<'_, K>,
    at: &Polynomial<K::Element>,
    p: &Polynomial<K::Element>,
) -> Result<Polynomial<Polynomial<K::Element>>, Error> {
    let lifted = polynomial::map(k, extension, p, |c| Ok(extension.embed(c)))?;
    polynomial::translate(extension, &lifted, at)
}

/// The exponents at the poles of `a` and at infinity; `None` when the
/// elimination for one of them passed its limit.
pub fn singular_points<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
) -> Result<Option<Singularities<K::Element>>, Error> {
    let k = f.constants;
    let mut poles = Polynomial::constant(k, k.one());
    for entry in a.iter().flatten() {
        poles = polynomial::least_common_multiple(k, &poles, &entry.denominator)?;
    }
    let mut finite = Vec::new();
    for (factor, _) in k.factor(&poles)? {
        let extension = ExtensionField::new(k, &factor)?;
        let functions = FunctionField::new(&extension);
        let at = extension.generator()?;
        let coordinate = Polynomial::monomial(&extension, extension.one(), 1);
        let mut matrix = Vec::with_capacity(a.len());
        for row in a {
            let mut entries = Vec::with_capacity(row.len());
            for entry in row {
                let above = moved(k, &extension, &at, &entry.numerator)?;
                let below = moved(k, &extension, &at, &entry.denominator)?;
                let above = polynomial::multiply(&extension, &above, &coordinate)?;
                entries.push(functions.fraction(&above, &below)?);
            }
            matrix.push(entries);
        }
        let Some(local) = exponents_of_system(&extension, &matrix)? else {
            return Ok(None);
        };
        finite.push(FinitePoint { factor, local });
    }
    // x = 1/τ and δ = -x d/dx.
    let mut matrix = Vec::with_capacity(a.len());
    for row in a {
        let mut entries = Vec::with_capacity(row.len());
        for entry in row {
            entries.push(at_infinity(f, entry)?);
        }
        matrix.push(entries);
    }
    let Some(infinity) = exponents_of_system(k, &matrix)? else {
        return Ok(None);
    };
    Ok(Some(Singularities { finite, infinity }))
}

/// `-x a(x)` at `x = 1/τ`.
fn at_infinity<K: Field>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Fraction<K::Element>, Error> {
    let k = f.constants;
    let reversed = |p: &Polynomial<K::Element>| {
        Polynomial::new(k, p.coefficients().iter().rev().cloned().collect())
    };
    let power = |n: usize| Polynomial::monomial(k, k.one(), n);
    let above = polynomial::multiply(
        k,
        &reversed(&a.numerator),
        &power(a.denominator.degree_or_zero()),
    )?;
    let below = polynomial::multiply(
        k,
        &reversed(&a.denominator),
        &power(a.numerator.degree_or_zero() + 1),
    )?;
    f.negate(&f.fraction(&above, &below)?)
}

/// Every solution of `Y' = A Y` with rational `Yᵢ/Yⱼ` and `Yᵢ'/Yᵢ`.
pub fn hyperexponential_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
) -> Result<SystemSolutions<K::Element>, Error> {
    if a.len() > SIZE {
        return Ok(SystemSolutions::open());
    }
    match singular_points(f, a)? {
        Some(singularities) => system_solutions_with(f, a, &singularities),
        None => Ok(SystemSolutions::open()),
    }
}

/// The solutions whose behavior at each singular point is one of those
/// listed.
pub fn system_solutions_with<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    singularities: &Singularities<K::Element>,
) -> Result<SystemSolutions<K::Element>, Error> {
    let size = a.len();
    let mut spaces: Vec<HyperexponentialSpace<K::Element>> = Vec::new();
    let mut within_limit = true;
    let mut dimension = 0;
    let covered = search_exponents(f, singularities, |w, degree| {
        let unknowns = usize::try_from(degree)
            .ok()
            .and_then(|degree| degree.checked_add(1)?.checked_mul(size))
            .filter(|unknowns| *unknowns <= UNKNOWNS);
        let Some(unknowns) = unknowns else {
            within_limit = false;
            return Ok(true);
        };
        let vectors = polynomial_vectors(f, a, w, unknowns / size.max(1))?;
        if !vectors.is_empty() {
            dimension += vectors.len();
            spaces.push(HyperexponentialSpace {
                logarithmic_derivative: w.clone(),
                vectors,
            });
        }
        Ok(dimension < size)
    })?;
    let all = dimension >= size;
    let complete = all || (covered.complete && within_limit);
    Ok(SystemSolutions {
        spaces,
        complete,
        complete_over_extensions: all || (complete && covered.complete_over_extensions),
    })
}

/// The vectors `P` of polynomials with `length` coefficients each and
/// `P' = (A - w) P`.
fn polynomial_vectors<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    w: &Fraction<K::Element>,
    length: usize,
) -> Result<Vec<Vec<Polynomial<K::Element>>>, Error> {
    let k = f.constants;
    let size = a.len();
    let mut shifted = a.clone();
    for (index, row) in shifted.iter_mut().enumerate() {
        row[index] = f.subtract(&row[index], w)?;
    }
    // Each equation times its own common denominator.
    let mut equations = Vec::new();
    for (index, row) in shifted.iter().enumerate() {
        let mut common = Polynomial::constant(k, k.one());
        for entry in row {
            common = polynomial::least_common_multiple(k, &common, &entry.denominator)?;
        }
        let mut whole = Vec::with_capacity(size);
        let mut height = common.degree_or_zero() + length;
        for entry in row {
            let (scale, _) = polynomial::divide_with_remainder(k, &common, &entry.denominator)?;
            let entry = polynomial::multiply(k, &entry.numerator, &scale)?;
            height = height.max(entry.degree_or_zero() + length);
            whole.push(entry);
        }
        let first = equations.len();
        equations.resize(first + height, vec![k.zero(); size * length]);
        for (column, entry) in whole.iter().enumerate() {
            for (power, c) in entry.coefficients().iter().enumerate() {
                if k.is_zero(c) {
                    continue;
                }
                let c = k.negate(c)?;
                for own in 0..length {
                    equations[first + power + own][column * length + own] = c.clone();
                }
            }
        }
        for (power, c) in common.coefficients().iter().enumerate() {
            for own in 1..length {
                let slot = &mut equations[first + power + own - 1][index * length + own];
                *slot = k.add(slot, &k.multiply(c, &k.integer(own as i64)?)?)?;
            }
        }
    }
    Ok(linear_algebra::null_space(k, equations, size * length)?
        .iter()
        .map(|vector| {
            vector
                .chunks(length)
                .map(|own| Polynomial::new(k, own.to_vec()))
                .collect()
        })
        .collect())
}

/// Every pair `(Y, c)` with rational `Y` and `Y' = A Y + Σ cⱼ gⱼ`, as a
/// basis over the constants; and whether these are all.
pub type RationalVectors<E> = (Vec<(Vec<Fraction<E>>, Vec<E>)>, bool);

/// The rational solutions, those with right sides as solutions of the
/// larger system with the constants `cⱼ` as further components.
pub fn rational_solutions<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &RationalMatrix<K::Element>,
    right: &[Vec<Fraction<K::Element>>],
) -> Result<RationalVectors<K::Element>, Error> {
    let k = f.constants;
    let (size, all) = (a.len(), a.len() + right.len());
    if all > SIZE {
        return Ok((Vec::new(), false));
    }
    let mut larger = vec![vec![f.zero(); all]; all];
    for (row, entries) in larger.iter_mut().zip(a) {
        for (slot, entry) in row.iter_mut().zip(entries) {
            slot.clone_from(entry);
        }
    }
    for (column, g) in right.iter().enumerate() {
        for (row, entry) in larger.iter_mut().zip(g) {
            row[size + column].clone_from(entry);
        }
    }
    let Some(mut singularities) = singular_points(f, &larger)? else {
        return Ok((Vec::new(), false));
    };
    // A rational function has an integer order, and no irregular part. Each
    // conjugate point has the same one.
    for point in &mut singularities.finite {
        let extension = ExtensionField::new(k, &point.factor)?;
        keep_integers(&extension, &mut point.local);
    }
    keep_integers(k, &mut singularities.infinity);
    let found = system_solutions_with(f, &larger, &singularities)?;
    let mut basis = Vec::new();
    for space in &found.spaces {
        // With integer residues, exp(∫ w) is a product of powers.
        let scale = product_of_powers(f, &space.logarithmic_derivative)?;
        let Some(scale) = scale else {
            return Ok((Vec::new(), false));
        };
        for vector in &space.vectors {
            let mut values = Vec::with_capacity(all);
            for p in vector {
                values.push(f.multiply(&scale, &f.polynomial(p))?);
            }
            let constants = values
                .split_off(size)
                .iter()
                .map(|value| {
                    f.constant_value(value)
                        .ok_or_else(|| crate::internal("a constant component is not constant"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            basis.push((values, constants));
        }
    }
    Ok((basis, found.complete))
}

fn keep_integers<K: ConstantField>(k: &K, local: &mut LocalExponents<K::Element>) {
    local.exponents.retain(|exponent| {
        exponent.irregular.iter().all(|c| k.is_zero(c))
            && k.integer_value(&exponent.power).is_some()
    });
    local.outside_field = false;
}

/// The largest exponent written out.
const EXPONENT: i64 = 400;

/// The rational `r` with `r'/r = w = Σ nᵢ pᵢ'/pᵢ`, or `None` when an
/// exponent is above the limit.
fn product_of_powers<K: ConstantField>(
    f: &FunctionField<'_, K>,
    w: &Fraction<K::Element>,
) -> Result<Option<Fraction<K::Element>>, Error> {
    let k = f.constants;
    let parts = crate::operator::integrate_logarithmic_derivative(f, w)?;
    if f.constant_value(&parts.rational).is_none() || !f.is_zero(&parts.rest) {
        return Err(crate::internal("a rational solution with an exponential"));
    }
    let mut product = f.one();
    for (factor, exponent) in &parts.logarithms {
        let Some(exponent) = k.integer_value(exponent) else {
            return Err(crate::internal("a rational solution with a root"));
        };
        if exponent.abs() > EXPONENT {
            return Ok(None);
        }
        product = f.multiply(&product, &f.power(&f.polynomial(factor), exponent)?)?;
    }
    Ok(Some(product))
}
