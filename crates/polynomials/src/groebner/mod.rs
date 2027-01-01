//! Gröbner bases of polynomial ideals over the rationals and over the
//! integers modulo a prime: Buchberger's algorithm with the Gebauer–Möller
//! criteria and the sugar strategy, then interreduction to the reduced
//! basis, which is unique for the ideal and the monomial order; and F4,
//! which reduces many critical pairs in one matrix.
//!
//! Modulo a prime F4 does the work. Over the rationals the two algorithms
//! take turns until one of them has the basis ([`f4`]), since the better
//! one depends on coefficients that nobody knows in advance.
//!
//! Large graded reverse lexicographic problems can first try modular
//! matrix batches with exact certification. The fraction-free path keeps
//! elements as primitive integer polynomials (reduction steps `s p - t m g` with
//! `s lc(p) = t lc(g)`, contents removed along the way). With cofactors
//! requested it runs over the rationals instead, carrying for each element
//! its expression in the inputs.
//!
//! Over a number field ([`number_field`]) and over rational functions in
//! parameters ([`parameters`]) the same two algorithms work one after the
//! other, and [`certify`] proves what F4 finds.
//!
//! Like factorization, this is a search algorithm: its results are
//! checked, not verified. A reduced basis is checkable by Buchberger's
//! criterion (every S-polynomial reduces to zero), by reducing each input
//! to zero, and by multiplying back the cofactors.

mod algorithm;
mod buchberger;
mod certify;
mod coefficients;
mod convert;
mod f4;
mod fglm;
mod graded;
mod graph;
mod lifting;
mod number_field;
mod packed;
mod pairs;
mod parameters;
mod reduction;
mod shape;
mod signature;
mod sparse;
mod work;

use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_number_theory::Modulus;

use crate::{
    Monomial, MonomialOrder, MultivariateIntegerPolynomial, MultivariateRationalPolynomial,
    PolynomialError,
};

pub use algorithm::GroebnerAlgorithm;
use buchberger::{Computation, reduced_basis};
use coefficients::{Coefficients, Integers, Rationals, Residues};
pub use parameters::ParametricGroebnerBasis;
use reduction::{Divisor, Divisors, Element, reduce};
use sparse::{Sparse, mask};
use work::Meter;

/// A reduced Gröbner basis over the rationals with, for each element, its
/// cofactors: `basis[i] = Σ_k cofactors[i][k] * inputs[k]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroebnerCofactors {
    pub basis: Vec<MultivariateRationalPolynomial>,
    pub cofactors: Vec<Vec<MultivariateRationalPolynomial>>,
}

impl MultivariateRationalPolynomial {
    /// The reduced Gröbner basis of the ideal `polynomials` generate, in
    /// their (common) monomial order: monic elements sorted by decreasing
    /// leading monomial. Empty for the zero ideal, `[1]` for the whole
    /// ring.
    pub fn groebner_basis(
        polynomials: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<Vec<MultivariateRationalPolynomial>, PolynomialError> {
        let Some((count, order)) = rational_ring(polynomials)? else {
            return Ok(Vec::new());
        };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::cleared(&convert::from_rational(polynomial)?, run)?);
        }
        integral_basis(&inputs, count, order, run)?
            .iter()
            .map(|element| convert::monic(element, order, run))
            .collect()
    }

    /// [`groebner_basis`](Self::groebner_basis) with cofactors expressing
    /// each element in `polynomials`. Cofactors are not unique; they
    /// depend on the algorithm. Small systems are computed over the
    /// rationals, carrying the cofactors through every step. Beyond a limit
    /// of counted work they come from a second replay of F4, and the
    /// identity has been checked by multiplying out.
    pub fn groebner_basis_with_cofactors(
        polynomials: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<GroebnerCofactors, PolynomialError> {
        let result = Self::groebner_basis_with_cofactors_by(None, polynomials, run)?;
        Ok(result.expect("Buchberger's algorithm finishes"))
    }

    /// The same by one algorithm alone, for tests. `None` when F4 gives up.
    #[doc(hidden)]
    pub fn groebner_basis_with_cofactors_by(
        algorithm: Option<GroebnerAlgorithm>,
        polynomials: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<Option<GroebnerCofactors>, PolynomialError> {
        let Some((count, order)) = rational_ring(polynomials)? else {
            return Ok(Some(GroebnerCofactors {
                basis: Vec::new(),
                cofactors: Vec::new(),
            }));
        };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::from_rational(polynomial)?);
        }
        let ring = Rationals { run };
        let mut exact = Computation::new(&ring, order, count + 1, &inputs, true);
        let meter = Meter::with_limit(GroebnerAlgorithm::head_start(
            algorithm,
            COFACTORS_HEAD_START,
        ));
        let mut elements = None;
        while elements.is_none() && !meter.is_exhausted() {
            elements = exact.advance(&meter)?;
        }
        let elements = match elements {
            Some(elements) => elements,
            None => {
                let result = cofactors_by_f4(&inputs, count + 1, order, run)?;
                if result.is_some() || algorithm == Some(GroebnerAlgorithm::F4) {
                    return Ok(result);
                }
                meter.allow(u64::MAX);
                exact
                    .advance(&meter)?
                    .expect("an unlimited computation finishes")
            }
        };
        let mut basis = Vec::with_capacity(elements.len());
        let mut cofactors = Vec::with_capacity(elements.len());
        for element in &elements {
            basis.push(convert::to_rational(&element.polynomial, order, run)?);
            let mut row = Vec::with_capacity(element.cofactors.len());
            for cofactor in &element.cofactors {
                row.push(convert::to_rational(cofactor, order, run)?);
            }
            cofactors.push(row);
        }
        Ok(Some(GroebnerCofactors { basis, cofactors }))
    }

    /// Division by `divisors` in order (Cox, Little, and O'Shea, section
    /// 2.3), reducing every term: `(quotients, remainder)` with `self =
    /// Σ quotients[i] * divisors[i] + remainder` and no term of the
    /// remainder divisible by a divisor's leading monomial. When the
    /// divisors are a Gröbner basis the remainder is the normal form,
    /// which is zero exactly for members of the ideal.
    pub fn reduce(
        &self,
        divisors: &[MultivariateRationalPolynomial],
        run: &Run,
    ) -> Result<
        (
            Vec<MultivariateRationalPolynomial>,
            MultivariateRationalPolynomial,
        ),
        PolynomialError,
    > {
        let mut all = vec![self.clone()];
        all.extend_from_slice(divisors);
        rational_ring(&all)?;
        check_nonzero(divisors.iter().map(|d| d.is_zero()))?;
        let order = self.order();
        let mut sparse = Vec::with_capacity(divisors.len());
        for divisor in divisors {
            sparse.push(convert::from_rational(divisor)?);
        }
        let (quotients, remainder) = divide(
            &Rationals { run },
            order,
            convert::from_rational(self)?,
            sparse,
        )?;
        let mut result = Vec::with_capacity(quotients.len());
        for quotient in &quotients {
            result.push(convert::to_rational(quotient, order, run)?);
        }
        Ok((result, convert::to_rational(&remainder, order, run)?))
    }
}

/// The work of Buchberger's algorithm with cofactors before F4 takes over.
const COFACTORS_HEAD_START: u64 = 1 << 26;

fn cofactors_by_f4(
    inputs: &[Sparse<Rational>],
    width: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<GroebnerCofactors>, PolynomialError> {
    let mut integral = Vec::with_capacity(inputs.len());
    for input in inputs {
        integral.push(convert::cleared(input, run)?);
    }
    let found = f4::rational_basis_with_cofactors(&integral, width, order, run)?;
    let Some((elements, parts)) = found else {
        return Ok(None);
    };
    let zero = MultivariateRationalPolynomial::zero(width - 1, order);
    let mut basis = Vec::with_capacity(elements.len());
    let mut cofactors = Vec::with_capacity(elements.len());
    for (element, parts) in elements.iter().zip(parts) {
        basis.push(convert::monic(element, order, run)?);
        let mut row = vec![zero.clone(); inputs.len()];
        for (number, mut cofactor) in parts {
            // The integral input is this multiple of the given one.
            let integral = Rational::from_integer(integral[number].coefficients[0].clone());
            let scale = integral.divide(&inputs[number].coefficients[0], run)?;
            for coefficient in &mut cofactor.coefficients {
                *coefficient = coefficient.multiply(&scale, run)?;
            }
            row[number] = convert::to_rational(&cofactor, order, run)?;
        }
        cofactors.push(row);
    }
    Ok(Some(GroebnerCofactors { basis, cofactors }))
}

impl MultivariateIntegerPolynomial {
    /// The reduced Gröbner basis over the rationals of the ideal
    /// `polynomials` generate, each element scaled to a primitive integer
    /// polynomial with a positive leading coefficient, sorted by
    /// decreasing leading monomial.
    pub fn groebner_basis(
        polynomials: &[MultivariateIntegerPolynomial],
        run: &Run,
    ) -> Result<Vec<MultivariateIntegerPolynomial>, PolynomialError> {
        let Some((count, order)) = integer_ring(polynomials)? else {
            return Ok(Vec::new());
        };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::from_integer(polynomial)?);
        }
        Ok(integral_basis(&inputs, count, order, run)?
            .iter()
            .map(|element| convert::to_integer(element, order))
            .collect())
    }

    /// The reduced Gröbner basis of the ideal the images of `polynomials`
    /// generate over the integers modulo the prime `modulus`: monic
    /// elements with residues in `0..p`, sorted by decreasing leading
    /// monomial. A composite modulus may fail with
    /// [`PolynomialError::NotInvertible`]; the caller checks primality.
    pub fn groebner_basis_modulo(
        polynomials: &[MultivariateIntegerPolynomial],
        modulus: Modulus,
        run: &Run,
    ) -> Result<Vec<MultivariateIntegerPolynomial>, PolynomialError> {
        let Some((count, order)) = integer_ring(polynomials)? else {
            return Ok(Vec::new());
        };
        let mut inputs = Vec::with_capacity(polynomials.len());
        for polynomial in polynomials {
            inputs.push(convert::residues(
                &convert::from_integer(polynomial)?,
                modulus,
            ));
        }
        Ok(modular_basis(&inputs, count + 1, order, modulus, run)?
            .iter()
            .map(|element| convert::residues_to_integer(element, order))
            .collect())
    }

    /// [`MultivariateRationalPolynomial::reduce`] over the integers modulo
    /// the prime `modulus`: quotients and remainder with residues in
    /// `0..p`.
    pub fn reduce_modulo(
        &self,
        divisors: &[MultivariateIntegerPolynomial],
        modulus: Modulus,
        run: &Run,
    ) -> Result<
        (
            Vec<MultivariateIntegerPolynomial>,
            MultivariateIntegerPolynomial,
        ),
        PolynomialError,
    > {
        let mut all = vec![self.clone()];
        all.extend_from_slice(divisors);
        integer_ring(&all)?;
        let order = self.order();
        let mut sparse = Vec::with_capacity(divisors.len());
        for divisor in divisors {
            sparse.push(convert::residues(&convert::from_integer(divisor)?, modulus));
        }
        check_nonzero(sparse.iter().map(|d| d.is_zero()))?;
        let dividend = convert::residues(&convert::from_integer(self)?, modulus);
        let (quotients, remainder) = divide(&Residues { modulus, run }, order, dividend, sparse)?;
        Ok((
            quotients
                .iter()
                .map(|quotient| convert::residues_to_integer(quotient, order))
                .collect(),
            convert::residues_to_integer(&remainder, order),
        ))
    }
}

fn modular_basis(
    inputs: &[Sparse<u64>],
    width: usize,
    order: MonomialOrder,
    modulus: Modulus,
    run: &Run,
) -> Result<Vec<Sparse<u64>>, PolynomialError> {
    // A single polynomial is its own basis and needs no matrix.
    if inputs.iter().filter(|p| !p.is_zero()).count() > 1
        && let Some(basis) = f4::modular_basis(inputs, width, order, modulus, run)?
    {
        return Ok(basis);
    }
    let ring = Residues { modulus, run };
    Ok(reduced_basis(&ring, order, width, inputs, false)?
        .into_iter()
        .map(|element| element.polynomial)
        .collect())
}

fn integral_basis(
    inputs: &[Sparse<Integer>],
    count: usize,
    order: MonomialOrder,
    run: &Run,
) -> Result<Vec<Sparse<Integer>>, PolynomialError> {
    if order == MonomialOrder::GradedReverseLexicographic {
        match graded::basis(inputs, count, run) {
            Ok(Some(basis)) => return Ok(basis),
            Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
            Err(error) => return Err(error),
        }
    }
    if count == 3 && order == MonomialOrder::Lexicographic {
        match graph::basis(inputs, run) {
            Ok(Some(basis)) => return Ok(basis),
            Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
            Err(error) => return Err(error),
        }
    }
    if count == 2 && low_degree_eliminator(inputs) {
        match bivariate_basis(inputs, order, run) {
            Ok(Some(result)) => return Ok(result),
            Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
            Err(error) => return Err(error),
        }
    }
    if order == MonomialOrder::Lexicographic && count >= 4 && inputs.len() >= count {
        // Direct lex is cheaper on small multiaffine systems. Keep the
        // existing pure-power route independent of the larger-system heuristic.
        let mixed = count >= 5 && multilinear_system(inputs);
        if mixed || has_pure_powers(inputs, count) {
            let graded = MonomialOrder::GradedReverseLexicographic;
            let reordered: Vec<_> = inputs.iter().map(|p| p.reordered(graded)).collect();
            match graded_source(&reordered, count, run) {
                Ok(source) => match lex_from_graded(&source, &reordered, count + 1, mixed, run) {
                    Ok(Some(result)) => return Ok(result),
                    Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
                    Err(error) => return Err(error),
                },
                Err(PolynomialError::ExponentOverflow) => {}
                Err(error) => return Err(error),
            }
        }
    }
    f4::rational_basis(inputs, count + 1, order, run)
}

/// FGLM needs a proved source basis, not just good modular images. Use
/// the same exact lift as the graded operation; if it declines, take the
/// general route for the same scheduled systems.
fn graded_source(
    inputs: &[Sparse<Integer>],
    count: usize,
    run: &Run,
) -> Result<Vec<Element<Integer>>, PolynomialError> {
    // If every nonlinear input has the same quadratic lead, ordinary
    // reduction cancels those leads immediately. Dense tails alone are
    // not a reason to pay for a modular lift on such small systems.
    let mut nonlinear = inputs
        .iter()
        .filter(|p| !p.is_zero() && p.leading()[0] >= 2);
    if count >= 6
        && nonlinear.next().is_some_and(|first| {
            first.leading()[0] > 2 || nonlinear.any(|p| p.leading() != first.leading())
        })
    {
        match graded::basis(inputs, count, run) {
            Ok(Some(basis)) => return Ok(basis.into_iter().map(graded::plain).collect()),
            Ok(None) | Err(PolynomialError::ExponentOverflow) => {}
            Err(error) => return Err(error),
        }
    }
    let order = MonomialOrder::GradedReverseLexicographic;
    let basis = f4::rational_basis(inputs, count + 1, order, run)?;
    Ok(basis.into_iter().map(graded::plain).collect())
}

fn lex_from_graded(
    source: &[reduction::Element<Integer>],
    generators: &[Sparse<Integer>],
    width: usize,
    mixed: bool,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let limit = if mixed { 192 } else { fglm::DIMENSION_LIMIT };
    if let Some(basis) = fglm::lex_basis_bounded(source, generators, width, limit, run)? {
        return Ok(Some(basis));
    }
    if !mixed {
        return Ok(None);
    }
    // Use the same ideal's graded basis as generators when there is no
    // small finite quotient. This also handles positive-dimensional ideals.
    let lex = MonomialOrder::Lexicographic;
    let generators: Vec<_> = source.iter().map(|g| g.polynomial.reordered(lex)).collect();
    Ok(Some(
        buchberger::reduced_lex_from_basis(&Integers { run }, width, &generators)?
            .into_iter()
            .map(|g| g.polynomial)
            .collect(),
    ))
}

/// Eliminate a low-degree variable first. A univariate constraint limits
/// the degree of the remaining variable in the intermediate basis. Using
/// that basis as generators over the graded order avoids reducing the
/// original high-degree mixed terms against each other.
fn bivariate_basis(
    inputs: &[Sparse<Integer>],
    order: MonomialOrder,
    run: &Run,
) -> Result<Option<Vec<Sparse<Integer>>>, PolynomialError> {
    let lex = MonomialOrder::Lexicographic;
    let mut reordered = inputs.to_vec();
    for p in &mut reordered {
        swap_bivariate_axes(p);
        *p = p.reordered(lex);
    }
    let mut source = reduced_basis(&Integers { run }, lex, 3, &reordered, false)?;
    for g in &mut source {
        swap_bivariate_axes(&mut g.polynomial);
    }
    if order == lex {
        fglm::lex_basis(&source, 3, run)
    } else {
        let generators: Vec<_> = source
            .into_iter()
            .map(|g| g.polynomial.reordered(order))
            .collect();
        Ok(Some(
            reduced_basis(&Integers { run }, order, 3, &generators, false)?
                .into_iter()
                .map(|g| g.polynomial)
                .collect(),
        ))
    }
}

fn swap_bivariate_axes(p: &mut Sparse<Integer>) {
    for row in p.exponents.as_chunks_mut::<3>().0 {
        row.swap(1, 2);
    }
}

fn low_degree_eliminator(inputs: &[Sparse<Integer>]) -> bool {
    let mut mixed_degree = 0;
    let mut univariate_degree = u32::MAX;
    for p in inputs.iter().filter(|p| !p.is_zero()) {
        let mut x_degree = 0;
        let mut y_degree = 0;
        for i in 0..p.len() {
            let [_, x, y] = p.row(i) else {
                unreachable!("bivariate row")
            };
            if *y > 1 {
                return false;
            }
            if *y == 1 {
                mixed_degree = mixed_degree.max(*x);
            }
            x_degree = x_degree.max(*x);
            y_degree = y_degree.max(*y);
        }
        if y_degree == 0 {
            univariate_degree = univariate_degree.min(x_degree);
        }
    }
    // Leave sparse or low-degree problems on the direct path: there may
    // be little coefficient swell to offset the cost of two orders.
    (4..=16).contains(&univariate_degree) && mixed_degree >= univariate_degree / 2
}

/// Multiple multiaffine nonlinear generators can hide pure powers in
/// their consequences. Use graded order to find those before lex grows.
fn multilinear_system(inputs: &[Sparse<Integer>]) -> bool {
    let mut nonlinear = 0;
    for p in inputs {
        let mut mixed = false;
        for i in 0..p.len() {
            let row = p.row(i);
            if row[1..].iter().any(|&e| e > 1) {
                return false;
            }
            mixed |= row[0] > 1;
        }
        nonlinear += usize::from(mixed);
    }
    nonlinear >= 2
}

/// Scheduling only: multiple nonlinear directions make direct lex more
/// likely to grow, and may give a small finite quotient in graded order.
/// FGLM checks the leading ideal independently before using it.
fn has_pure_powers(inputs: &[Sparse<Integer>], count: usize) -> bool {
    let mut seen = 0u8;
    for p in inputs {
        for i in 0..p.len() {
            let row = p.row(i);
            if row[0] >= 2
                && let Some(j) = row[1..].iter().position(|&e| e == row[0])
            {
                seen |= 1 << j;
                if seen.count_ones() as usize == count {
                    return true;
                }
            }
        }
    }
    false
}

/// Whether the ideal with this Gröbner basis (given by its leading
/// monomials) is zero-dimensional: proper, with finitely many common zeros
/// over the algebraic closure. That holds exactly when every variable has
/// a pure power among the leading monomials (Cox, Little, and O'Shea,
/// section 5.3, theorem 6); the whole ring (a constant leading monomial)
/// has dimension -1 and is not.
pub fn is_zero_dimensional(leading_monomials: &[Monomial]) -> bool {
    let Some(first) = leading_monomials.first() else {
        return false;
    };
    let count = first.variable_count();
    let mut covered = vec![false; count];
    for monomial in leading_monomials {
        let exponents = monomial.exponents();
        if exponents.iter().all(|&e| e == 0) {
            return false;
        }
        let mut used = exponents
            .iter()
            .enumerate()
            .filter(|&(_, &exponent)| exponent > 0);
        if let (Some((variable, _)), None) = (used.next(), used.next()) {
            covered[variable] = true;
        }
    }
    covered.iter().all(|&c| c)
}

fn rational_ring(
    polynomials: &[MultivariateRationalPolynomial],
) -> Result<Option<(usize, MonomialOrder)>, PolynomialError> {
    convert::ring_of(polynomials.iter().map(|p| (p.variable_count(), p.order())))
}

fn integer_ring(
    polynomials: &[MultivariateIntegerPolynomial],
) -> Result<Option<(usize, MonomialOrder)>, PolynomialError> {
    convert::ring_of(polynomials.iter().map(|p| (p.variable_count(), p.order())))
}

fn check_nonzero(zeros: impl Iterator<Item = bool>) -> Result<(), PolynomialError> {
    for zero in zeros {
        if zero {
            return Err(PolynomialError::DivisionByZero);
        }
    }
    Ok(())
}

/// Quotients and a remainder.
type Division<V> = (Vec<Sparse<V>>, Sparse<V>);

/// Division with remainder over a field, every term reduced.
fn divide<R: Coefficients>(
    ring: &R,
    order: MonomialOrder,
    dividend: Sparse<R::Value>,
    divisors: Vec<Sparse<R::Value>>,
) -> Result<Division<R::Value>, PolynomialError> {
    let width = dividend.width;
    let mut elements = Vec::with_capacity(divisors.len());
    let mut list = Vec::with_capacity(divisors.len());
    for (index, polynomial) in divisors.into_iter().enumerate() {
        list.push(Divisor {
            element: index,
            mask: mask(polynomial.leading()),
        });
        elements.push(Element {
            polynomial,
            cofactors: Vec::new(),
            sugar: 0,
        });
    }
    let mut quotients = vec![Sparse::zero(width); elements.len()];
    let divisors = Divisors {
        elements: &elements,
        list: &list,
    };
    let element = Element {
        polynomial: dividend,
        cofactors: Vec::new(),
        sugar: 0,
    };
    let remainder = reduce(ring, order, element, 0, &divisors, Some(&mut quotients))?;
    Ok((quotients, remainder.polynomial))
}
