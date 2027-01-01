//! One logarithm `t = log(u)` over the field below.
use super::*;

pub(super) fn search(tower: &RealTower<'_, '_, '_>, axis: usize, f: &F, u: &F) -> Outcome<Found> {
    let k = tower.field;
    let reduced = tower.reduce(axis, f)?;
    let mut found = Found {
        terms: Vec::new(),
        complete: !is_power(tower, u)?,
    };
    if !reduced.proper.is_zero() {
        let (a, d) = rational::lowest_terms(k, &reduced.proper, &reduced.squarefree)?;
        let (poles, higher) = linear_poles(tower, &a, &d)?;
        // Conjugate poles are not searched.
        found.complete &= !higher;
        for (pole, coefficient) in poles {
            let weight = k.divide(&coefficient, &tower.generators[axis].rate)?;
            match powers_of(tower, axis, &weight, u)? {
                Powers::Sum(sum) => {
                    for (power, c) in sum {
                        found.terms.push(integral(tower, axis, &pole, u, power, c)?);
                    }
                }
                Powers::None => {}
                Powers::Undecided => found.complete = false,
            }
        }
    }
    if axis == 1 && reduced.polynomial.degree() == Some(1) {
        let terms = dilogarithms(tower, axis, &reduced.polynomial.coefficient(k, 1), u)?;
        if !terms.is_empty() {
            found.complete = false;
            found.terms.extend(terms);
        }
    }
    Ok(found)
}

/// `c · uʳ Dt/(t − β)` is the derivative of `c exp(r β) Ei(r (t − β))`.
fn integral(
    tower: &RealTower<'_, '_, '_>,
    axis: usize,
    pole: &F,
    u: &F,
    power: i64,
    coefficient: F,
) -> Result<Term, Error> {
    let k = tower.field;
    let r = k.integer(power)?;
    let shift = k.negate(&k.multiply(&r, pole)?)?;
    let argument = k.add(&k.multiply(&r, &k.parameter(axis)?)?, &shift)?;
    let base = if power < 0 { k.inverse(u)? } else { u.clone() };
    let mut monomial = k.one();
    for _ in 0..power.unsigned_abs() {
        monomial = k.multiply(&monomial, &base)?;
    }
    Ok(Term::ExponentialIntegral {
        coefficient,
        monomial,
        argument,
        shift,
    })
}

enum Powers {
    /// `Σ c uʳ`, with the constant term left out: it is a residue.
    Sum(Vec<(i64, F)>),
    None,
    Undecided,
}

/// Writes an element as a Laurent polynomial in `u` over the constants. Its
/// growth in one generator must be that of its highest power, whose
/// coefficient is then the quotient of the leading coefficients, so each
/// step is forced. A Laurent polynomial in `u` with terms from `uᵐ` to `uⁿ`
/// has a height of at least `max(m, n)` times that of `u`, which ends the
/// search.
fn powers_of(tower: &RealTower<'_, '_, '_>, height: usize, f: &F, u: &F) -> Outcome<Powers> {
    let k = tower.field;
    let growth = |f: &F, axis: usize| -> Result<(i64, F, i64), Error> {
        let (n, d) = k.fraction(f, axis)?;
        let (above, below) = (n.degree_or_zero() as i64, d.degree_or_zero() as i64);
        Ok((above - below, n.leading_coefficient(k), above.max(below)))
    };
    let mut chosen = None;
    for axis in 0..height {
        let (degree, lead, _) = growth(u, axis)?;
        if degree != 0 {
            chosen = Some((axis, degree, lead));
            break;
        }
    }
    let Some((axis, step, lead)) = chosen else {
        return Ok(Powers::Undecided);
    };
    let largest = growth(f, axis)?.2;
    if largest > LARGEST_RESONANCE {
        return Err(Stop::Unsupported);
    }
    let mut rest = f.clone();
    let mut sum = Vec::new();
    while !k.is_zero(&rest) {
        k.check()?;
        let (degree, top, _) = growth(&rest, axis)?;
        let power = degree / step;
        if degree % step != 0 || power.abs() > largest {
            return Ok(Powers::None);
        }
        let (mut scale, mut value) = (k.one(), k.one());
        for _ in 0..power.unsigned_abs() {
            scale = k.multiply(&scale, &lead)?;
            value = k.multiply(&value, u)?;
        }
        if power < 0 {
            (scale, value) = (k.inverse(&scale)?, k.inverse(&value)?);
        }
        let c = k.divide(&top, &scale)?;
        if !tower.letters.is_constant(&c) {
            return Ok(Powers::None);
        }
        rest = k.subtract(&rest, &k.multiply(&c, &value)?)?;
        if power != 0 {
            sum.push((power, c));
        }
    }
    Ok(Powers::Sum(sum))
}

/// Whether `u` is a constant times a proper power. Then its roots are in
/// the field, and `Ei(r t + c)` with a fraction `r` could occur.
fn is_power(tower: &RealTower<'_, '_, '_>, u: &F) -> Result<bool, Error> {
    let mut common = 0;
    for poly in [&u.numerator, &u.denominator] {
        let factorization = poly
            .factor(tower.field.ctx.run())
            .map_err(crate::polynomial_error)?;
        for (factor, multiplicity) in factorization.factors {
            if !tower.letters.only_letters(&factor) {
                common = greatest_common_divisor(common, multiplicity);
            }
        }
    }
    Ok(common != 1)
}

fn greatest_common_divisor(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// `∫ g t` for a rational function `g`: after Hermite reduction only simple
/// poles are left, and `t/(x − b)` has an integral with dilogarithms if `u`
/// splits into linear factors. All of `g`'s poles must be linear too; then
/// the rest is a polynomial times `t`, which is elementary.
fn dilogarithms(tower: &RealTower<'_, '_, '_>, axis: usize, g: &F, u: &F) -> Outcome<Vec<Term>> {
    let k = tower.field;
    let reduced = tower.reduce(0, g)?;
    if reduced.proper.is_zero() {
        return Ok(Vec::new());
    }
    let (a, d) = rational::lowest_terms(k, &reduced.proper, &reduced.squarefree)?;
    let (n, e) = k.fraction(u, 0)?;
    let mut factors = Vec::new();
    for (poly, sign) in [(&n, 1), (&e, -1)] {
        for (i, part) in p::square_free(k, poly)?.iter().enumerate() {
            if part.degree_or_zero() == 0 {
                continue;
            }
            for factor in constant_factors(tower, part)? {
                if factor.degree_or_zero() > 1 {
                    return Ok(Vec::new());
                }
                let zero = k.negate(&factor.coefficient(k, 0))?;
                factors.push((zero, sign * (i as i64 + 1)));
            }
        }
    }
    let (poles, higher) = linear_poles(tower, &a, &d)?;
    if higher {
        return Ok(Vec::new());
    }
    Ok(poles
        .into_iter()
        .map(|(pole, residue)| Term::Dilogarithms {
            axis,
            residue,
            pole,
            factors: factors.clone(),
        })
        .collect())
}
