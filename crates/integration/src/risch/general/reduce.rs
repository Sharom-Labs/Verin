//! The integration algorithm over the admitted tower: normal poles, then
//! special poles and powers of the top generator, then the field below.
use super::*;
use crate::field::RationalField;
use crate::rational::{Factoring, LogarithmTerm};

/// Denominators above this degree would need too large a resultant.
const LARGEST_RESULTANT: usize = 24;

/// Why there is no elementary antiderivative.
pub(in crate::risch) enum Obstruction {
    Residues,
    Exponential { power: i64 },
    Primitive { power: usize },
    TangentPole { order: usize },
    Tangent,
}

impl std::fmt::Display for Obstruction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Residues => f.write_str(
                "A residue at a normal pole is not constant, after Hermite reduction; \
                 Liouville residues must be constant.",
            ),
            Self::Exponential { power } => write!(
                f,
                "The Risch differential equation for power {power} of an exponential \
                 has no solution in the field of its coefficients."
            ),
            Self::Primitive { power } => write!(
                f,
                "The coefficient of power {power} of a logarithm or an arctangent is not \
                 a derivative plus a constant multiple of that function's derivative."
            ),
            Self::TangentPole { order } => write!(
                f,
                "The coupled differential system for the pole of order {order} at \
                 t² + 1 = 0, with t a tangent, has no solution in the field of its \
                 coefficients."
            ),
            Self::Tangent => f.write_str(
                "The reduced coefficient of a tangent is not a constant multiple of the \
                 derivative of its argument.",
            ),
        }
    }
}

/// `exact + Σ Σ_α α log(s(α)) + Σ c log(t² + 1)`; each logarithm names the
/// generator its argument is a polynomial in.
pub(super) struct Answer {
    pub(super) exact: F,
    pub(super) logarithms: Vec<(usize, LogarithmTerm<F>)>,
    pub(super) tangents: Vec<(usize, Rational)>,
}

type RealTower<'a, 'c, 'w> = Tower<'a, K<'c, 'w>>;

pub(super) fn integrate(tower: &RealTower<'_, '_, '_>, f: &F) -> Outcome<Answer> {
    let k = tower.field;
    let mut answer = Answer {
        exact: k.zero(),
        logarithms: Vec::new(),
        tangents: Vec::new(),
    };
    let mut f = f.clone();
    for axis in (0..tower.generators.len()).rev() {
        k.check()?;
        if k.is_zero(&f) {
            break;
        }
        f = level(tower, axis, &f, &mut answer)?;
    }
    if !k.is_zero(&f) {
        return Err(crate::internal("integration left a constant").into());
    }
    Ok(answer)
}

/// Integrates everything in `f` that the generator takes part in, and
/// returns what remains for the field below.
fn level(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F, answer: &mut Answer) -> Outcome<F> {
    let k = tower.field;
    let reduced = tower.reduce(axis, f)?;
    answer.exact = k.add(&answer.exact, &reduced.exact)?;
    let mut polynomial = reduced.polynomial;
    if !reduced.proper.is_zero() {
        let terms = residues(tower, axis, &reduced.proper, &reduced.squarefree)?;
        for term in terms {
            let extra = polynomial_part(tower, axis, &term)?;
            polynomial = p::subtract(k, &polynomial, &extra)?;
            answer.logarithms.push((axis, term));
        }
    }
    match tower.generators[axis].kind {
        Kind::Primitive => primitive(tower, axis, polynomial, answer),
        Kind::Exponential => {
            let order = reduced.order as i64;
            let principal = reduced.principal.coefficients().iter().enumerate();
            let positive = polynomial.coefficients().iter().enumerate().skip(1);
            let terms: Vec<_> = principal
                .map(|(i, c)| (i as i64 - order, c))
                .chain(positive.map(|(i, c)| (i as i64, c)))
                .collect();
            exponential(tower, axis, &terms, answer)?;
            Ok(polynomial.coefficient(k, 0))
        }
        Kind::Tangent => {
            let polynomial = tangent_poles(
                tower,
                axis,
                reduced.order,
                reduced.principal,
                polynomial,
                answer,
            )?;
            tangent(tower, axis, polynomial, answer)
        }
    }
}

/// The residue criterion: the simple part has an elementary integral up to
/// the special and polynomial parts iff all residues are constant.
fn residues(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    a: &P,
    d: &P,
) -> Outcome<Vec<LogarithmTerm<F>>> {
    let k = tower.field;
    let (a, d) = rational::lowest_terms(k, a, d)?;
    if d.degree_or_zero() > LARGEST_RESULTANT {
        return Err(Stop::Unsupported);
    }
    let motion = tower.derive_polynomial(axis, &d)?;
    let resultant = rational::logarithm::resultant_in_t(k, &a, &d, &motion)?;
    let resultant = p::monic(k, &resultant)?;
    let Some(coefficients) = resultant
        .coefficients()
        .iter()
        .map(|c| k.as_rational(c))
        .collect::<Option<Vec<_>>>()
    else {
        k.check()?;
        // `as_rational` is exact for the constants of this field, ℚ.
        return Err(
            if resultant.coefficients().iter().all(|c| k.is_constant(c)) {
                Stop::Unsupported
            } else {
                Stop::NotElementary(Obstruction::Residues)
            },
        );
    };
    let q = &RationalField { ctx: k.ctx };
    let factors = q
        .irreducible_factors(&Polynomial::new(q, coefficients))?
        .iter()
        .map(|factor| p::map(q, k, factor, |c| Ok(k.rational(c))))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(rational::logarithm::differential(
        k, &a, &d, &motion, factors,
    )?)
}

/// The polynomial part of `Σ_α α Ds/s`, for `s` monic in the generator.
fn polynomial_part(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    term: &LogarithmTerm<F>,
) -> Result<P, Error> {
    let k = tower.field;
    let generator = &tower.generators[axis];
    let degree = term.s.degree_or_zero();
    let alpha = Polynomial::monomial(k, k.one(), 1);
    let linear = k.multiply(
        &k.multiply(&generator.rate, &k.integer(degree as i64)?)?,
        &trace(k, &term.q, &alpha)?,
    )?;
    Ok(match generator.kind {
        Kind::Primitive => P::zero(),
        Kind::Exponential => P::constant(k, linear),
        Kind::Tangent => {
            // s = tᵐ + a tᵐ⁻¹ + …: Ds = η (m t − a) s + lower terms.
            let next = degree
                .checked_sub(1)
                .and_then(|n| term.s.coefficients().get(n))
                .cloned()
                .unwrap_or_else(P::zero);
            let sum = trace(k, &term.q, &p::multiply(k, &alpha, &next)?)?;
            let constant = k.negate(&k.multiply(&generator.rate, &sum)?)?;
            P::new(k, vec![constant, linear])
        }
    })
}

/// `Σ r(α)` over the roots `α` of the monic `q`, by Newton's identities.
pub(super) fn trace(k: &K<'_, '_>, q: &P, r: &P) -> Result<F, Error> {
    let r = p::divide_with_remainder(k, r, q)?.1;
    let n = q.degree_or_zero();
    let mut sums = vec![k.integer(n as i64)?];
    let mut total = k.zero();
    for (power, c) in r.coefficients().iter().enumerate() {
        if power > 0 {
            let mut sum = k.multiply(&q.coefficient(k, n - power), &k.integer(power as i64)?)?;
            for i in 1..power {
                sum = k.add(
                    &sum,
                    &k.multiply(&q.coefficient(k, n - i), &sums[power - i])?,
                )?;
            }
            sums.push(k.negate(&sum)?);
        }
        total = k.add(&total, &k.multiply(c, &sums[power])?)?;
    }
    Ok(total)
}

/// A solution with the first right side taken once, scaled to that.
fn particular(k: &K<'_, '_>, found: Vec<Solution<F>>) -> Result<Option<(F, Vec<Rational>)>, Error> {
    let run = k.ctx.run();
    for solution in found {
        let Some(first) = solution.constants.first().filter(|c| !c.is_zero()) else {
            continue;
        };
        let scale = first.reciprocal()?;
        let constants = solution.constants[1..]
            .iter()
            .map(|c| c.multiply(&scale, run))
            .collect::<Result<Vec<_>, _>>()?;
        let value = k.multiply(&solution.value, &k.rational(&scale))?;
        return Ok(Some((value, constants)));
    }
    Ok(None)
}

fn add_term(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    answer: &mut Answer,
    term: &P,
) -> Result<(), Error> {
    let k = tower.field;
    answer.exact = k.add(&answer.exact, &tower.assemble(axis, term)?)?;
    Ok(())
}

/// Limited integration of each coefficient: `a = Dq + c Dt` contributes
/// `q tⁿ + c tⁿ⁺¹/(n + 1)`.
fn primitive(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    mut polynomial: P,
    answer: &mut Answer,
) -> Outcome<F> {
    let k = tower.field;
    // A constant is a multiple of Dx; above that it is left to the field
    // below.
    let lowest = usize::from(axis > 0);
    while let Some(n) = polynomial.degree().filter(|&n| n >= lowest) {
        k.check()?;
        let rights = [
            polynomial.leading_coefficient(k),
            tower.generators[axis].rate.clone(),
        ];
        let found = tower.solutions(axis, &k.zero(), &rights)?;
        let Some((value, constants)) = particular(k, found)? else {
            return Err(Stop::NotElementary(Obstruction::Primitive { power: n }));
        };
        let [c] = constants.as_slice() else {
            return Err(crate::internal("a solution has the wrong length").into());
        };
        let c = k.divide(&k.rational(&c.negate()), &k.integer(n as i64 + 1)?)?;
        let term = p::add(
            k,
            &Polynomial::monomial(k, value, n),
            &Polynomial::monomial(k, c, n + 1),
        )?;
        add_term(tower, axis, answer, &term)?;
        polynomial = p::subtract(k, &polynomial, &tower.derive_polynomial(axis, &term)?)?;
        if polynomial.degree().is_some_and(|m| m >= n) {
            return Err(crate::internal("limited integration left a solved degree").into());
        }
    }
    Ok(polynomial.coefficient(k, 0))
}

/// `∫ a tʲ = q tʲ` with `Dq + jη q = a`, for every power but 0.
fn exponential(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    terms: &[(i64, &F)],
    answer: &mut Answer,
) -> Outcome<()> {
    let k = tower.field;
    let t = k.parameter(axis)?;
    for &(power, a) in terms {
        if k.is_zero(a) {
            continue;
        }
        let rate = k.multiply(&tower.generators[axis].rate, &k.integer(power)?)?;
        let found = tower.solutions(axis, &rate, std::slice::from_ref(a))?;
        let Some((value, _)) = particular(k, found)? else {
            return Err(Stop::NotElementary(Obstruction::Exponential { power }));
        };
        let monomial = evaluate(
            k,
            &Polynomial::monomial(k, k.one(), power.unsigned_abs() as usize),
            &if power < 0 { k.inverse(&t)? } else { t.clone() },
        )?;
        answer.exact = k.add(&answer.exact, &k.multiply(&value, &monomial)?)?;
    }
    Ok(())
}

/// Poles at `s = t² + 1`, from the highest order down: `q/sʳ` has
/// derivative `(Dq − 2rη t q)/sʳ`, so `q` solves an equation modulo `s`.
fn tangent_poles(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    order: usize,
    mut principal: P,
    polynomial: P,
    answer: &mut Answer,
) -> Outcome<P> {
    let k = tower.field;
    let prime = tower
        .special(axis)
        .ok_or_else(|| crate::internal("a tangent has a special prime"))?;
    for r in (1..=order).rev() {
        k.check()?;
        let right = p::divide_with_remainder(k, &principal, &prime)?.1;
        let mut image = P::zero();
        if !right.is_zero() {
            let factor = k.integer(-2 * r as i64)?;
            let rate = P::monomial(k, k.multiply(&tower.generators[axis].rate, &factor)?, 1);
            let found = <K<'_, '_> as Scalars>::solve_modulo_special(
                tower,
                axis,
                &rate,
                std::slice::from_ref(&right),
            )?;
            let run = k.ctx.run();
            let mut solved = None;
            for solution in found {
                if let Some(c) = solution.constants.first().filter(|c| !c.is_zero()) {
                    let scale = Rational::ONE.divide(c, run).map_err(Error::from)?;
                    solved = Some(p::scale(k, &solution.value, &k.rational(&scale))?);
                    break;
                }
            }
            let Some(q) = solved else {
                return Err(Stop::NotElementary(Obstruction::TangentPole { order: r }));
            };
            image = p::add(
                k,
                &tower.derive_polynomial(axis, &q)?,
                &p::multiply(k, &rate, &q)?,
            )?;
            let power = p::power(k, &prime, r as u32)?;
            answer.exact = k.add(&answer.exact, &tower.quotient(axis, &q, &power)?)?;
        }
        let (rest, remainder) =
            p::divide_with_remainder(k, &p::subtract(k, &principal, &image)?, &prime)?;
        if !remainder.is_zero() {
            return Err(crate::internal("the coupled system left a solved pole").into());
        }
        principal = rest;
    }
    Ok(p::add(k, &polynomial, &principal)?)
}

/// Powers of a tangent: `D(tⁿ⁻¹)` starts with `(n − 1)η tⁿ`, and
/// `D log(t² + 1) = 2η t`.
fn tangent(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    mut polynomial: P,
    answer: &mut Answer,
) -> Outcome<F> {
    let k = tower.field;
    let rate = tower.generators[axis].rate.clone();
    while let Some(n) = polynomial.degree().filter(|&n| n >= 2) {
        k.check()?;
        let divisor = k.multiply(&rate, &k.integer(n as i64 - 1)?)?;
        let c = k.divide(&polynomial.leading_coefficient(k), &divisor)?;
        let term = Polynomial::monomial(k, c, n - 1);
        add_term(tower, axis, answer, &term)?;
        polynomial = p::subtract(k, &polynomial, &tower.derive_polynomial(axis, &term)?)?;
    }
    let linear = polynomial.coefficient(k, 1);
    if !k.is_zero(&linear) {
        let c = k.divide(&linear, &k.multiply(&rate, &k.integer(2)?)?)?;
        if !k.is_constant(&c) {
            return Err(Stop::NotElementary(Obstruction::Tangent));
        }
        let c = k.as_rational(&c).ok_or(Stop::Unsupported)?;
        answer.tangents.push((axis, c));
    }
    Ok(polynomial.coefficient(k, 0))
}
