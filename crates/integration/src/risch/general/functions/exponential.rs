//! One exponential `t = exp(u)` over the field below.
use super::*;

/// The longest chain `w, Dw/η, …` of weights of polylogarithms.
const MOST_POLYLOGARITHMS: usize = 16;

pub(super) fn search(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F, u: &F) -> Outcome<Found> {
    let k = tower.field;
    let reduced = tower.reduce(axis, f)?;
    let mut found = Found {
        terms: Vec::new(),
        // A varying residue cannot come from a term over the constants.
        complete: true,
    };
    if !reduced.proper.is_zero() {
        let (a, d) = rational::lowest_terms(k, &reduced.proper, &reduced.squarefree)?;
        found.terms = polylogarithms(tower, axis, &a, &d)?;
    }
    for (power, a) in powers(&reduced) {
        if k.is_zero(&a) {
            continue;
        }
        k.check()?;
        let rate = k.multiply(&tower.generators[axis].rate, &k.integer(power)?)?;
        let solved = tower.solutions(axis, &rate, std::slice::from_ref(&a))?;
        if reduce::particular(k, solved)?.is_some() {
            continue;
        }
        let exponent = k.multiply(u, &k.integer(power)?)?;
        let part = one_power(tower, axis, power, &a, &exponent, &rate)?;
        found.terms.extend(part.terms);
        found.complete &= part.complete;
    }
    Ok(found)
}

/// A pole at `t = β` with coefficient `ρ η β`: with `w = t/β`,
///
/// `D(−ρ Li₁(w) + ρ₁ Li₂(w) − ρ₂ Li₃(w) + …) = ρ η t/(t − β)`
///
/// for `Dρ = η ρ₁`, `Dρ₁ = η ρ₂`, …, since `D Liₖ₊₁(w) = η Liₖ(w)` and
/// `Li₁(w) = −log(1 − w)`. The chain ends if `ρ` is a polynomial in `u`
/// over the constants.
fn polylogarithms(tower: &RealTower<'_, '_, '_>, axis: usize, a: &P, d: &P) -> Outcome<Vec<Term>> {
    let k = tower.field;
    let rate = &tower.generators[axis].rate;
    let t = k.parameter(axis)?;
    let mut terms = Vec::new();
    for (pole, coefficient) in constant_poles(tower, a, d)?.linear {
        // t = 0 is the special prime and no factor of d.
        let mut weight = k.divide(&coefficient, &k.multiply(rate, &pole)?)?;
        if tower.letters.is_constant(&weight) {
            continue;
        }
        let mut weights = Vec::new();
        while !k.is_zero(&weight) && weights.len() <= MOST_POLYLOGARITHMS {
            let next = k.divide(&tower.derive(&weight)?, rate)?;
            weights.push(weight);
            weight = next;
        }
        if k.is_zero(&weight) {
            terms.push(Term::Polylogarithms {
                argument: k.divide(&t, &pole)?,
                rate: rate.clone(),
                weights,
            });
        }
    }
    Ok(terms)
}

/// A right side that an error function or exponential integrals can
/// contribute.
struct Candidate {
    right: F,
    /// The minimal polynomial of its constants `τ`.
    minimal: P,
    /// `(r, v)` with `w − τ = r v²`, for an error function.
    root: Option<(F, F)>,
}

/// `∫ a exp(w)` for `w = j u`: solves
///
/// `Dy + Dw y = a − Σ cᵢ Dw/(w − τᵢ) − c Dv`,
///
/// where `w − τ = r v²` in the last term. The parametric Risch equation
/// finds all constants at once.
///
/// `w − τ` and `w − τ′` can both be squares, as for `w = −x² − 1/x²` and
/// `τ = ±2`. If such a pair is conjugate, its error functions are not among
/// the candidates, and the search is not complete.
fn one_power(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    power: i64,
    a: &F,
    w: &F,
    rate: &F,
) -> Outcome<Found> {
    let k = tower.field;
    let mut complete = true;
    let mut candidates = Vec::new();
    let poles = k.polynomial_fraction(a.denominator.clone(), k.one().denominator)?;
    for minimal in values_at_zeros(tower, axis, w, &poles)? {
        for right in conjugate_traces(k, w, rate, &minimal)? {
            candidates.push(Candidate {
                right,
                minimal: minimal.clone(),
                root: None,
            });
        }
    }
    // Every zero of w − τ = r v² is one of Dw.
    let critical = k.polynomial_fraction(rate.numerator.clone(), k.one().denominator)?;
    for minimal in values_at_zeros(tower, axis, w, &critical)? {
        if minimal.degree_or_zero() > 1 {
            // If each w − τ is a constant times a square, so is their product.
            let product = evaluate(k, &minimal, w)?;
            if constant_times_square(tower, &product)?.is_some() {
                complete = false;
            }
            continue;
        }
        let shifted = k.add(w, &minimal.coefficient(k, 0))?;
        if let Some((square, root)) = constant_times_square(tower, &shifted)? {
            candidates.push(Candidate {
                right: tower.derive(&root)?,
                minimal,
                root: Some((square, root)),
            });
        }
    }
    let mut rights = vec![a.clone()];
    rights.extend(candidates.iter().map(|c| c.right.clone()));
    let solved = tower.solutions(axis, rate, &rights)?;
    let Some((_, constants)) = reduce::particular(k, solved)? else {
        return Ok(Found {
            terms: Vec::new(),
            complete,
        });
    };
    let t = k.parameter(axis)?;
    let base = if power < 0 { k.inverse(&t)? } else { t };
    let monomial = evaluate(
        k,
        &Polynomial::monomial(k, k.one(), power.unsigned_abs() as usize),
        &base,
    )?;
    let mut terms = Vec::new();
    let mut found = candidates.into_iter().zip(constants);
    while let Some((candidate, c)) = found.next() {
        let degree = candidate.minimal.degree_or_zero();
        let coefficient = k.negate(&c)?;
        if degree > 1 {
            // The right sides of one minimal polynomial are neighbors, in
            // the order of the powers of its root.
            let mut weights = vec![coefficient];
            while weights.len() < degree {
                let Some((_, c)) = found.next() else {
                    return Err(crate::internal("conjugate candidates are incomplete").into());
                };
                weights.push(k.negate(&c)?);
            }
            if weights.iter().any(|c| !k.is_zero(c)) {
                terms.push(Term::ConjugateIntegrals {
                    minimal: candidate.minimal,
                    weights,
                    monomial: monomial.clone(),
                    phase: w.clone(),
                });
            }
            continue;
        }
        if k.is_zero(&coefficient) {
            continue;
        }
        let shift = candidate.minimal.coefficient(k, 0);
        let monomial = monomial.clone();
        terms.push(match candidate.root {
            Some((square, root)) => Term::ErrorFunction {
                coefficient,
                monomial,
                root,
                square,
                shift,
            },
            None => Term::ExponentialIntegral {
                coefficient,
                monomial,
                argument: k.add(w, &shift)?,
                shift,
            },
        });
    }
    Ok(Found { terms, complete })
}

/// Minimal polynomials of the constants `τ` that `w` can take at a zero of
/// the polynomial `zeros`, and of those for which `w − τ` has no zeros: 0,
/// and the value of `w` at infinity.
pub(super) fn values_at_zeros(
    tower: &RealTower<'_, '_, '_>,
    height: usize,
    w: &F,
    zeros: &F,
) -> Outcome<Vec<P>> {
    let k = tower.field;
    let mut found = vec![Polynomial::monomial(k, k.one(), 1)];
    let mut add = |q: P| {
        if !found.contains(&q) {
            found.push(q);
        }
    };
    for axis in 0..height {
        k.check()?;
        let (n, d) = k.fraction(w, axis)?;
        if n.degree_or_zero() == 0 && d.degree_or_zero() == 0 {
            continue;
        }
        if n.degree() == d.degree() {
            let value = n.leading_coefficient(k);
            if tower.letters.is_constant(&value) {
                add(Polynomial::new(k, vec![k.negate(&value)?, k.one()]));
            }
        }
        let (zeros, _) = k.fraction(zeros, axis)?;
        for part in p::square_free(k, &zeros)? {
            if part.degree_or_zero() == 0 {
                continue;
            }
            if part.degree_or_zero() > LARGEST_RESULTANT {
                return Err(Stop::Unsupported);
            }
            // res(part, n − τ d) vanishes at τ = w(zero).
            let resultant = rational::logarithm::resultant_in_t(k, &n, &part, &d)?;
            if resultant.is_zero() {
                continue;
            }
            for q in constant_factors(tower, &resultant)? {
                add(q);
            }
        }
    }
    Ok(found)
}

/// `(r, v)` with `f = r v²` and `r` constant.
pub(super) fn constant_times_square(
    tower: &RealTower<'_, '_, '_>,
    f: &F,
) -> Result<Option<(F, F)>, Error> {
    let k = tower.field;
    let mut halves = [k.one(), k.one()];
    for (half, poly) in halves.iter_mut().zip([&f.numerator, &f.denominator]) {
        let factorization = poly.factor(k.ctx.run()).map_err(crate::polynomial_error)?;
        for (factor, multiplicity) in factorization.factors {
            if tower.letters.only_letters(&factor) {
                continue;
            }
            if multiplicity % 2 == 1 {
                return Ok(None);
            }
            let factor = k.polynomial_fraction(factor, k.one().denominator)?;
            for _ in 0..multiplicity / 2 {
                *half = k.multiply(half, &factor)?;
            }
        }
    }
    let [numerator, denominator] = halves;
    let root = k.divide(&numerator, &denominator)?;
    if tower.letters.is_constant(&root) {
        return Ok(None);
    }
    let square = k.divide(f, &k.multiply(&root, &root)?)?;
    Ok(tower.letters.is_constant(&square).then_some((square, root)))
}
