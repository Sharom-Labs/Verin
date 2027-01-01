//! The integration algorithm over the admitted tower: normal poles, then
//! special poles and powers of the top generator, then the field below.
use super::functions::{self, Term};
use super::*;
use crate::field::RationalField;
use crate::rational::{Factoring, LogarithmTerm};

/// Values of the letters about which a proof says nothing.
#[derive(Clone, Debug, Default)]
pub struct ExceptionalValues {
    /// The common zeros of each list of polynomials in the letters.
    pub zeros: Vec<Vec<Expr>>,
    /// There are also values at which an element becomes an integer, a
    /// polynomial splits, or a rational relation appears. These can be
    /// infinitely many.
    pub arithmetic: bool,
}

/// Why there is no elementary antiderivative.
pub(in crate::risch) enum Obstruction {
    Residues,
    Exponential {
        power: i64,
    },
    Primitive {
        power: usize,
    },
    TangentPole {
        order: usize,
    },
    Tangent,
    /// Nor with error functions and exponential and logarithmic integrals.
    WithFunctions(Box<Obstruction>),
    /// With letters: where the proof holds.
    Generic {
        reason: Box<Obstruction>,
        scope: String,
        exceptions: ExceptionalValues,
    },
}

impl std::fmt::Display for Obstruction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::WithFunctions(reason) => write!(
                f,
                "{reason} There is none with error functions, exponential integrals, and \
                 logarithmic integrals either."
            ),
            Self::Generic { reason, scope, .. } => write!(f, "{reason}{scope}"),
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

/// `exact + Σ Σ_α α log(s(α)) + Σ c log(t² + 1)` and the terms that are not
/// elementary; each logarithm names the generator its argument is a
/// polynomial in.
#[derive(Clone)]
pub(super) struct Answer {
    pub(super) exact: F,
    pub(super) logarithms: Vec<(usize, LogarithmTerm<F>)>,
    /// The coefficients are constants.
    pub(super) tangents: Vec<(usize, F)>,
    pub(super) functions: Vec<Term>,
}

/// Which functions an answer may have.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Allowed {
    Elementary,
    /// Also error functions, exponential integrals, and polylogarithms.
    Special,
}

type RealTower<'a, 'c, 'w> = Tower<'a, K<'c, 'w>>;

/// An antiderivative whose derivative was compared with `f` in the field of
/// the tower.
pub(super) fn integrate(tower: &RealTower<'_, '_, '_>, f: &F, allowed: Allowed) -> Outcome<Answer> {
    let k = tower.field;
    let given = f;
    let mut answer = Answer {
        exact: k.zero(),
        logarithms: Vec::new(),
        tangents: Vec::new(),
        functions: Vec::new(),
    };
    let mut f = f.clone();
    for axis in (0..tower.generators.len()).rev() {
        k.check()?;
        if k.is_zero(&f) {
            break;
        }
        f = match allowed {
            Allowed::Elementary => level(tower, axis, &f, &mut answer)?,
            Allowed::Special => special_level(tower, axis, &f, &mut answer)?,
        };
    }
    if !k.is_zero(&f) {
        return Err(crate::internal("integration left a constant").into());
    }
    // The comparison records no conditions: it is no step of the search.
    if !k.without_conditions(|| certificate::confirms_answer(tower, given, &answer))? {
        return Err(crate::internal("an antiderivative has the wrong derivative").into());
    }
    Ok(answer)
}

/// A level that is elementary, or becomes so when the derivatives of other
/// terms are taken away.
fn special_level(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    f: &F,
    answer: &mut Answer,
) -> Outcome<F> {
    let k = tower.field;
    let before = answer.clone();
    let reason = match level(tower, axis, f, answer) {
        Err(Stop::NotElementary(reason)) => reason,
        other => return other,
    };
    *answer = before;
    let found = functions::search(tower, axis, f)?;
    let refuse = |reason: Obstruction| {
        if found.complete {
            Stop::NotElementary(Obstruction::WithFunctions(Box::new(reason)))
        } else {
            Stop::NotElementary(reason)
        }
    };
    if found.terms.is_empty() {
        return Err(refuse(reason));
    }
    let mut rest = f.clone();
    for term in &found.terms {
        let derivative = term
            .checked_derivative(tower)?
            .ok_or_else(|| crate::internal("a special function was found wrongly"))?;
        rest = k.subtract(&rest, &derivative)?;
    }
    match level(tower, axis, &rest, answer) {
        Ok(below) => {
            answer.functions.extend(found.terms);
            Ok(below)
        }
        Err(Stop::NotElementary(_)) => Err(refuse(reason)),
        Err(other) => Err(other),
    }
}

/// Integrates everything in `f` that the generator takes part in, and
/// returns what remains for the field below.
fn level(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F, answer: &mut Answer) -> Outcome<F> {
    let k = tower.field;
    let reduced = tower.reduce(axis, f)?;
    answer.exact = k.add(&answer.exact, &reduced.exact)?;
    let mut polynomial = reduced.polynomial.clone();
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
            // The logarithms change only the power 0.
            exponential(tower, axis, &powers(&reduced), answer)?;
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

/// The coefficients of all powers of an exponential but the power 0.
pub(super) fn powers(reduced: &super::tower::Reduced<F>) -> Vec<(i64, F)> {
    let order = reduced.order as i64;
    let principal = reduced.principal.coefficients().iter().enumerate();
    let positive = reduced.polynomial.coefficients().iter().enumerate();
    principal
        .map(|(i, c)| (i as i64 - order, c.clone()))
        .chain(positive.skip(1).map(|(i, c)| (i as i64, c.clone())))
        .collect()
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
    let varies = |c: &&F| !tower.letters.is_constant(c);
    if let Some(c) = resultant.coefficients().iter().find(varies) {
        assume_varies(tower, c)?;
        return Err(Stop::NotElementary(Obstruction::Residues));
    }
    let rational = resultant
        .coefficients()
        .iter()
        .map(|c| k.as_rational(c))
        .collect::<Option<Vec<_>>>();
    let factors = match rational {
        Some(coefficients) => {
            let q = &RationalField { ctx: k.ctx };
            q.irreducible_factors(&Polynomial::new(q, coefficients))?
                .iter()
                .map(|factor| p::map(q, k, factor, |c| Ok(k.rational(c))))
                .collect::<Result<Vec<_>, _>>()?
        }
        // Its coefficients have letters.
        None => k.factor_over_integers(&resultant)?,
    };
    Ok(rational::logarithm::differential(
        k, &a, &d, &motion, factors,
    )?)
}

/// Record that an element is not constant: a partial derivative in some
/// generator is not zero.
fn assume_varies(tower: &RealTower<'_, '_, '_>, c: &F) -> Result<(), Error> {
    let k = tower.field;
    if !tower.letters.any() {
        return Ok(());
    }
    for axis in 0..tower.generators.len() {
        let partial = k.partial(c, axis)?;
        if !k.is_zero(&partial) {
            return k.assume_nonzero(&partial);
        }
    }
    Ok(())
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
pub(super) fn particular(
    k: &K<'_, '_>,
    found: Vec<Solution<F>>,
) -> Result<Option<(F, Vec<F>)>, Error> {
    for solution in found {
        let Some(first) = solution.constants.first().filter(|c| !k.is_zero(c)) else {
            continue;
        };
        let scale = k.inverse(first)?;
        let constants = solution.constants[1..]
            .iter()
            .map(|c| k.multiply(c, &scale))
            .collect::<Result<Vec<_>, _>>()?;
        let value = k.multiply(&solution.value, &scale)?;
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
        let c = k.divide(&k.negate(c)?, &k.integer(n as i64 + 1)?)?;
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
    terms: &[(i64, F)],
    answer: &mut Answer,
) -> Outcome<()> {
    let k = tower.field;
    let t = k.parameter(axis)?;
    for (power, a) in terms {
        let power = *power;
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
            let mut solved = None;
            for solution in found {
                if let Some(c) = solution.constants.first().filter(|c| !k.is_zero(c)) {
                    solved = Some(p::scale(k, &solution.value, &k.inverse(c)?)?);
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
        if !tower.letters.is_constant(&c) {
            assume_varies(tower, &c)?;
            return Err(Stop::NotElementary(Obstruction::Tangent));
        }
        answer.tangents.push((axis, c));
    }
    Ok(polynomial.coefficient(k, 0))
}
