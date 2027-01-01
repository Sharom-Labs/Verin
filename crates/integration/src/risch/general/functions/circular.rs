//! One tangent `t = tan(v)`, for sines and cosines of `2 r v`.
//!
//! With `s = t² + 1`, `cos(2 r v)` and `sin(2 r v)` are polynomials over
//! `sʳ`. The coefficient at the pole of order `r` is an element of `K(ⅈ)`,
//! the residue field at `s`, and there `exp(−2 ⅈ r v)` has the coefficient
//! `4ʳ` while `exp(2 ⅈ r v)` has no pole. So the integral of one frequency is
//! one Risch equation over `K(ⅈ)`, as for an exponential, and its constants
//! are pairs of rational numbers.
use super::exponential::{constant_times_square, values_at_zeros};
use super::*;

/// `(cos(2 r v), sin(2 r v))`: the parts of `(1 + ⅈ t)²ʳ/(1 + t²)ʳ`.
pub(super) fn waves(k: &K<'_, '_>, axis: usize, harmonic: usize) -> Result<[F; 2], Error> {
    let t = k.parameter(axis)?;
    let norm = k.add(&k.one(), &k.multiply(&t, &t)?)?;
    let (mut real, mut imaginary) = (k.one(), k.zero());
    let mut scale = k.one();
    for _ in 0..harmonic {
        for _ in 0..2 {
            (real, imaginary) = (
                k.subtract(&real, &k.multiply(&imaginary, &t)?)?,
                k.add(&imaginary, &k.multiply(&real, &t)?)?,
            );
        }
        scale = k.multiply(&scale, &norm)?;
    }
    Ok([k.divide(&real, &scale)?, k.divide(&imaginary, &scale)?])
}

/// What the integral of a wave times `right` can be.
enum Shape {
    /// `right = Dw/argument`, for a sine and a cosine integral.
    Argument(F),
    /// `right = D(root)`, for Fresnel integrals of `square · root²`.
    Square { square: F, root: F },
}

struct Candidate {
    right: F,
    shift: F,
    shape: Shape,
}

pub(super) fn search(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F, v: &F) -> Outcome<Found> {
    let k = tower.field;
    let nothing = || Found {
        terms: Vec::new(),
        complete: false,
    };
    let prime = tower
        .special(axis)
        .ok_or_else(|| crate::internal("a tangent has a special prime"))?;
    let mut rest = f.clone();
    let mut terms = Vec::new();
    for harmonic in (1..=tower.reduce(axis, f)?.order).rev() {
        k.check()?;
        let reduced = tower.reduce(axis, &rest)?;
        if reduced.order < harmonic {
            continue;
        }
        let right = p::divide_with_remainder(k, &reduced.principal, &prime)?.1;
        let double = k.multiply(&tower.generators[axis].rate, &k.integer(2)?)?;
        let slope = k.multiply(&double, &k.integer(harmonic as i64)?)?;
        let w = k.multiply(v, &k.integer(2 * harmonic as i64)?)?;
        let rate = P::monomial(k, k.negate(&slope)?, 1);
        let solve = |rights: &[P]| -> Outcome<Option<(P, Vec<F>)>> {
            let found = <K<'_, '_> as Scalars>::solve_modulo_special(tower, axis, &rate, rights)?;
            for solution in found {
                if let Some(c) = solution.constants.first().filter(|c| !k.is_zero(c)) {
                    let scale = k.inverse(c)?;
                    let constants = solution.constants[1..]
                        .iter()
                        .map(|c| k.multiply(c, &scale))
                        .collect::<Result<_, _>>()?;
                    return Ok(Some((p::scale(k, &solution.value, &scale)?, constants)));
                }
            }
            Ok(None)
        };
        let solution = match solve(std::slice::from_ref(&right))? {
            Some((q, _)) => q,
            None => {
                let candidates = candidates(tower, axis, &right, &w, &slope)?;
                // Each with a cosine and with a sine. Modulo s these are
                // 4ʳ/2 and ⅈ 4ʳ/2.
                let mut rights = vec![right];
                for candidate in &candidates {
                    rights.push(Polynomial::constant(k, candidate.right.clone()));
                    rights.push(Polynomial::monomial(k, candidate.right.clone(), 1));
                }
                let Some((q, constants)) = solve(&rights)? else {
                    return Ok(nothing());
                };
                let mut size = k.inverse(&k.integer(-2)?)?;
                for _ in 0..harmonic {
                    size = k.multiply(&size, &k.integer(4)?)?;
                }
                for (candidate, pair) in candidates.into_iter().zip(constants.as_chunks::<2>().0) {
                    if pair.iter().all(|c| k.is_zero(c)) {
                        continue;
                    }
                    let term = Term::Circular {
                        axis,
                        harmonic,
                        cosine: k.divide(&pair[0], &size)?,
                        sine: k.divide(&pair[1], &size)?,
                        shift: candidate.shift,
                        kind: match candidate.shape {
                            Shape::Argument(argument) => Circular::Integral { argument },
                            Shape::Square { square, root } => Circular::Fresnel { square, root },
                        },
                    };
                    let derivative = term
                        .checked_derivative(tower)?
                        .ok_or_else(|| crate::internal("a wave was found wrongly"))?;
                    rest = k.subtract(&rest, &derivative)?;
                    terms.push(term);
                }
                q
            }
        };
        let power = p::power(k, &prime, harmonic as u32)?;
        let exact = tower.quotient(axis, &solution, &power)?;
        rest = k.subtract(&rest, &tower.derive(&exact)?)?;
    }
    Ok(Found {
        terms,
        complete: false,
    })
}

/// `w` is the phase, with the derivative `slope`. Only rational constants
/// are tried, so nothing follows if there is no combination.
fn candidates(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    right: &P,
    w: &F,
    slope: &F,
) -> Outcome<Vec<Candidate>> {
    let k = tower.field;
    let polynomial = |poly: &Multi| k.polynomial_fraction(poly.clone(), k.one().denominator);
    let mut found = Vec::new();
    let mut shifts = Vec::new();
    for c in right.coefficients() {
        for minimal in values_at_zeros(tower, axis, w, &polynomial(&c.denominator)?)? {
            let shift = minimal.coefficient(k, 0);
            if minimal.degree_or_zero() > 1 || shifts.contains(&shift) {
                continue;
            }
            let argument = k.add(w, &shift)?;
            found.push(Candidate {
                right: k.divide(slope, &argument)?,
                shift: shift.clone(),
                shape: Shape::Argument(argument),
            });
            shifts.push(shift);
        }
    }
    for minimal in values_at_zeros(tower, axis, w, &polynomial(&slope.numerator)?)? {
        if minimal.degree_or_zero() > 1 {
            continue;
        }
        let shift = minimal.coefficient(k, 0);
        if let Some((square, root)) = constant_times_square(tower, &k.add(w, &shift)?)?
            // The formula needs the sign.
            && k.as_rational(&square).is_some()
        {
            found.push(Candidate {
                right: tower.derive(&root)?,
                shift,
                shape: Shape::Square { square, root },
            });
        }
    }
    Ok(found)
}
