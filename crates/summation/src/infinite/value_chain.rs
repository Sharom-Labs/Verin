//! Summation theorems derived from one another, with the limits at infinity.
//!
//! Let one parameter `c` move by `s` in each step, and let `S(c)` be the
//! series and `V(c)` its claimed value. Four parts give `S = V`:
//!
//! 1. `t'(n) - λ(c) t(n) = R(n+1) t(n+1) - R(n) t(n)` with `R(0) = 0`, an
//!    identity of rational functions in `n` and the parameters
//!    ([`super::shift_certificate`]).
//! 2. `R(n) t(n)` tends to zero. Inside the disk of convergence it does; at
//!    the border it behaves like `nᵖ`, and `Re p < 0` does not get worse
//!    from step to step. So `S(c+s) = λ(c) S(c)`.
//! 3. Term by term, the series tends to a simpler one, whose value `W` is
//!    known, and there is a convergent series that bounds all of them, so
//!    `S(c + m s)` tends to `W` (Tannery's theorem).
//! 4. `Π_m λ(c + m s)` converges, and `V(c) Π_m λ(c + m s) = W` is an
//!    identity of gamma functions: after the duplication formula all of
//!    them cancel.
//!
//! Hence `S(c) Π λ = W = V(c) Π λ`. The bounds are for real parameters in a
//! nonempty open set, the region. Both sides are analytic in every
//! parameter where the theorem's hypotheses hold, and that set is
//! connected, so the theorem holds there.
//!
//! In Lean: `Finset.sum_range_sub`, `tendsto_tsum_of_dominated_convergence`,
//! `Complex.Gamma_mul_Gamma_add_half`, and
//! `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`.

use verin_kernel::{Error, Rational};
use verin_polynomials::MultivariateIntegerPolynomial;

use super::growth::leading;
use super::hypergeometric::{Condition, Series, Theorem, Value, ratio_of};
use super::shift_certificate::{ShiftRelation, shift_relation_by, verify_shift};
use super::theorems::statement;
use crate::field::{
    ConstantField, Field, Fraction, FunctionField, ParameterField, ParameterFraction,
};
use crate::polynomial::{self, Polynomial};
use crate::product::{GammaQuotient, InfiniteProduct, infinite_product};

type Functions<'b, 'c, 'w> = FunctionField<'b, ParameterField<'c, 'w>>;

/// The series that is reached in the limit.
#[derive(Clone, Debug, PartialEq)]
pub enum Limit {
    /// Only the first term, 1, is left.
    One,
    /// The series of a simpler theorem.
    Theorem(Theorem, Vec<ParameterFraction>),
}

/// One theorem, for symbols as parameters, from the one in its limit.
#[derive(Clone, Debug, PartialEq)]
pub struct Link {
    pub theorem: Theorem,
    pub parameters: Vec<ParameterFraction>,
    pub relation: ShiftRelation<ParameterFraction>,
    /// `Π_m λ(c + m s)`.
    pub product: GammaQuotient<ParameterFraction>,
    pub limit: Limit,
    /// Where the bounds of the second and third part hold.
    pub region: Vec<Condition<ParameterFraction>>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ValueChain {
    /// Each link ends where the next one starts.
    pub links: Vec<Link>,
    /// The theorem at the end that is only cited; with `None` the
    /// chain is whole.
    pub rests_on: Option<Theorem>,
}

/// The moving parameter and its step, and the limit.
fn plan(theorem: Theorem, parameters: &[ParameterFraction]) -> Option<(Vec<i64>, Limit)> {
    let pick = |indices: &[usize]| -> Option<Vec<ParameterFraction>> {
        indices
            .iter()
            .map(|index| parameters.get(*index).cloned())
            .collect()
    };
    Some(match theorem {
        Theorem::Gauss => (vec![0, 0, 1], Limit::One),
        Theorem::Bailey => (vec![0, 2], Limit::One),
        Theorem::Kummer => (vec![2, 0], Limit::Theorem(Theorem::Binomial, pick(&[1])?)),
        Theorem::Dixon => (
            vec![0, 0, -1],
            Limit::Theorem(Theorem::Kummer, pick(&[0, 1])?),
        ),
        Theorem::Watson => (
            vec![0, 0, 1],
            Limit::Theorem(Theorem::GaussSecond, pick(&[0, 1])?),
        ),
        Theorem::Whipple => (
            vec![0, 1, 0],
            Limit::Theorem(Theorem::Bailey, pick(&[0, 2])?),
        ),
        _ => return None,
    })
}

/// Derives the theorem for the symbols `parameters` of the field, or gives
/// `None` where no plan is known or a part fails.
pub fn derive(
    f: &Functions<'_, '_, '_>,
    theorem: Theorem,
    parameters: &[ParameterFraction],
) -> Result<Option<ValueChain>, Error> {
    let k = f.constants;
    let mut links = Vec::new();
    let mut current = (theorem, parameters.to_vec());
    loop {
        k.check()?;
        let (theorem, parameters) = current;
        let Some((step, mut limit)) = plan(theorem, &parameters) else {
            // The binomial series is the definition of the power.
            let known = theorem == Theorem::Binomial;
            return Ok((!links.is_empty()).then_some(ValueChain {
                links,
                rests_on: (!known).then_some(theorem),
            }));
        };
        if let Limit::Theorem(Theorem::Binomial, all) = &mut limit {
            all.push(k.integer(-1)?);
        }
        let Some(relation) = shift_relation_by(f, theorem, &parameters, step)? else {
            return Ok(None);
        };
        let Some(product) = product_of_factors(f, &parameters, &relation)? else {
            return Ok(None);
        };
        let Some(region) = region(f, theorem, &parameters, &relation, &limit)? else {
            return Ok(None);
        };
        let link = Link {
            theorem,
            parameters,
            relation,
            product,
            limit,
            region,
        };
        if !verify(f, &link)? {
            return Ok(None);
        }
        let next = link.limit.clone();
        links.push(link);
        match next {
            Limit::One => {
                return Ok(Some(ValueChain {
                    links,
                    rests_on: None,
                }));
            }
            Limit::Theorem(theorem, parameters) => current = (theorem, parameters),
        }
    }
}

/// Every part of a link, from the statements of the theorems.
pub fn verify(f: &Functions<'_, '_, '_>, link: &Link) -> Result<bool, Error> {
    Ok(
        verify_shift(f, link.theorem, &link.parameters, &link.relation)?
            && region(
                f,
                link.theorem,
                &link.parameters,
                &link.relation,
                &link.limit,
            )?
            .as_ref()
                == Some(&link.region)
            && product_of_factors(f, &link.parameters, &link.relation)?.as_ref()
                == Some(&link.product)
            && values_agree(f, link)?,
    )
}

/// The index of the one parameter that moves, when it is a symbol.
fn moving(
    k: &ParameterField<'_, '_>,
    parameters: &[ParameterFraction],
    step: &[i64],
) -> Result<Option<(usize, i64)>, Error> {
    let mut moved = step.iter().enumerate().filter(|(_, step)| **step != 0);
    let (Some((place, step)), None) = (moved.next(), moved.next()) else {
        return Ok(None);
    };
    for index in 0..k.count {
        if parameters.get(place) == Some(&k.parameter(index)?) {
            return Ok(Some((index, *step)));
        }
    }
    Ok(None)
}

/// `p` with the symbol `index` replaced by itself plus `step · n`.
fn along(
    f: &Functions<'_, '_, '_>,
    p: &MultivariateIntegerPolynomial,
    index: usize,
    step: i64,
) -> Result<Polynomial<ParameterFraction>, Error> {
    let k = f.constants;
    let line = Polynomial::new(k, vec![k.parameter(index)?, k.integer(step)?]);
    let mut total = Polynomial::zero();
    for (monomial, value) in p.terms() {
        k.check()?;
        let mut c = k.rational(&Rational::from_integer(value.clone()));
        let mut moved = 0;
        for (other, &exponent) in monomial.exponents().iter().enumerate() {
            if other == index {
                moved = exponent;
                continue;
            }
            for _ in 0..exponent {
                c = k.multiply(&c, &k.parameter(other)?)?;
            }
        }
        let part = polynomial::scale(k, &polynomial::power(k, &line, moved)?, &c)?;
        total = polynomial::add(k, &total, &part)?;
    }
    Ok(total)
}

/// `Π_{m≥0} λ(c + m s)`, when it converges to a value other than zero.
fn product_of_factors(
    f: &Functions<'_, '_, '_>,
    parameters: &[ParameterFraction],
    relation: &ShiftRelation<ParameterFraction>,
) -> Result<Option<GammaQuotient<ParameterFraction>>, Error> {
    let Some((index, step)) = moving(f.constants, parameters, &relation.step)? else {
        return Ok(None);
    };
    let factor: Fraction<ParameterFraction> = f.fraction(
        &along(f, &relation.factor.numerator, index, step)?,
        &along(f, &relation.factor.denominator, index, step)?,
    )?;
    Ok(match infinite_product(f, &factor, &[], 0)? {
        InfiniteProduct::Value(value) => Some(value),
        _ => None,
    })
}

/// The second and third part: the conditions under which the boundary term
/// vanishes in every step and a convergent series bounds all others, or
/// `None` when the series do not tend to the limit.
fn region(
    f: &Functions<'_, '_, '_>,
    theorem: Theorem,
    parameters: &[ParameterFraction],
    relation: &ShiftRelation<ParameterFraction>,
    limit: &Limit,
) -> Result<Option<Vec<Condition<ParameterFraction>>>, Error> {
    let k = f.constants;
    let mut next = Vec::with_capacity(parameters.len());
    for (parameter, step) in parameters.iter().zip(&relation.step) {
        next.push(k.add(parameter, &k.integer(*step)?)?);
    }
    let old = statement(k, theorem, parameters)?.series;
    let new = statement(k, theorem, &next)?.series;
    let mut found = Vec::new();

    // The boundary term, now and in every later step.
    if let Some(power) = &relation.power {
        let Some(later) = shift_relation_by(f, theorem, &next, relation.step.clone())? else {
            return Ok(None);
        };
        let Some(change) = later
            .power
            .as_ref()
            .map(|later| k.subtract(later, power))
            .transpose()?
            .and_then(|change| k.rational_value(&change))
        else {
            return Ok(None);
        };
        if change.signum() > 0 {
            return Ok(None);
        }
        found.push(Condition::PositiveRealPart(k.negate(power)?));
    }

    // The parameters that stay, and those that move with their rates.
    let (upper, above) = separate(k, &old.upper, &new.upper)?;
    let (lower, below) = separate(k, &old.lower, &new.lower)?;
    let one = k.one();
    let limit_series = match (above.as_slice(), below.as_slice()) {
        // (y + m l)_n grows, and the later series are smaller.
        ([], [(_, rate)]) if rate.signum() > 0 => None,
        ([(x, u)], [(y, l)]) if l.signum() > 0 => {
            let run = k.ctx().run();
            let quotient = u.divide(l, run)?;
            let size = quotient.abs().subtract(&Rational::ONE, run)?.signum();
            if size > 0 || (size < 0 && u.signum() < 0) {
                return Ok(None);
            }
            // With 0 < u < l, (x + m u + j)/(y + m l + j) decreases in m for
            // all but finitely many j.
            let series = Series {
                upper: upper.clone(),
                lower: lower.clone(),
                argument: k.multiply(&old.argument, &k.rational(&quotient))?,
            };
            if size == 0 {
                // |x + m u + j| ≤ y + m l + j, up to finitely many factors
                // that stay bounded, so the limit itself is the bound, and
                // has to converge absolutely. That needs x ≤ y for u = l,
                // and x + y ≥ 0 for u = -l.
                let gap = if u.signum() < 0 {
                    k.add(x, y)?
                } else {
                    k.subtract(y, x)?
                };
                found.push(Condition::PositiveRealPart(gap));
                let growth = leading(f, &ratio_of(f, &series)?)?;
                let scale = k.rational_value(&growth.scale);
                let border = scale.map(|scale| scale.abs().subtract(&Rational::ONE, run));
                match border.transpose()?.map(|border| border.signum()) {
                    Some(-1) => {}
                    Some(0) if growth.degree == 0 => found.push(Condition::PositiveRealPart(
                        k.negate(&k.add(&growth.next, &one)?)?,
                    )),
                    _ => return Ok(None),
                }
            }
            Some(series)
        }
        _ => return Ok(None),
    };
    let agrees = match (limit, limit_series) {
        (Limit::One, None) => true,
        (Limit::Theorem(theorem, parameters), Some(series)) => {
            let stated = statement(k, *theorem, parameters)?.series;
            stated.argument == series.argument
                && same(&stated.upper, &series.upper)
                && same(&stated.lower, &series.lower)
        }
        _ => false,
    };
    Ok(agrees.then_some(found))
}

fn same(a: &[ParameterFraction], b: &[ParameterFraction]) -> bool {
    a.len() == b.len()
        && a.iter()
            .all(|x| a.iter().filter(|y| *y == x).count() == b.iter().filter(|y| *y == x).count())
}

type Moving = Vec<(ParameterFraction, Rational)>;

fn separate(
    k: &ParameterField<'_, '_>,
    old: &[ParameterFraction],
    new: &[ParameterFraction],
) -> Result<(Vec<ParameterFraction>, Moving), Error> {
    let (mut still, mut moved) = (Vec::new(), Vec::new());
    for (a, b) in old.iter().zip(new) {
        match k.rational_value(&k.subtract(b, a)?) {
            Some(rate) if rate.is_zero() => still.push(a.clone()),
            Some(rate) => moved.push((a.clone(), rate)),
            None => return Err(crate::internal("a parameter moves by a symbol")),
        }
    }
    Ok((still, moved))
}

/// `2^two π^(pi/2) Π Γ(z)^e`.
struct GammaForm {
    two: ParameterFraction,
    pi: i64,
    gammas: Vec<(ParameterFraction, i64)>,
}

impl GammaForm {
    fn push(&mut self, argument: &ParameterFraction, exponent: i64) {
        match self.gammas.iter_mut().find(|(z, _)| z == argument) {
            Some((_, old)) => *old += exponent,
            None => self.gammas.push((argument.clone(), exponent)),
        }
        self.gammas.retain(|(_, exponent)| *exponent != 0);
    }

    /// Multiplies by a value to the power `sign`; only powers of two are
    /// known here.
    fn include(
        &mut self,
        k: &ParameterField<'_, '_>,
        value: &Value<ParameterFraction>,
        sign: i64,
    ) -> Result<bool, Error> {
        if !k.is_one(&value.scale) || !value.pochhammers.is_empty() || value.exponential.is_some() {
            return Ok(false);
        }
        for (base, exponent) in &value.powers {
            if k.integer_value(base) != Some(2) {
                return Ok(false);
            }
            let part = k.multiply(exponent, &k.integer(sign)?)?;
            self.two = k.add(&self.two, &part)?;
        }
        self.pi += sign * value.root_of_pi;
        for (argument, above) in &value.gammas {
            self.push(argument, if *above { sign } else { -sign });
        }
        Ok(true)
    }

    /// `Γ(z) = 2^(z-1) π^(-1/2) Γ(z/2) Γ((z+1)/2)` for every `z` whose halves
    /// occur.
    fn halve(&mut self, k: &ParameterField<'_, '_>) -> Result<(), Error> {
        let half = k.ratio(1, 2)?;
        for (z, exponent) in self.gammas.clone() {
            let low = k.multiply(&z, &half)?;
            let high = k.add(&low, &half)?;
            let occurs = |w: &ParameterFraction| self.gammas.iter().any(|(z, _)| z == w);
            if !(occurs(&low) && occurs(&high)) {
                continue;
            }
            self.push(&z, -exponent);
            self.push(&low, exponent);
            self.push(&high, exponent);
            let part = k.multiply(&k.subtract(&z, &k.one())?, &k.integer(exponent)?)?;
            self.two = k.add(&self.two, &part)?;
            self.pi -= exponent;
        }
        Ok(())
    }
}

/// The fourth part: `V(c) Π λ / W = 1`.
fn values_agree(f: &Functions<'_, '_, '_>, link: &Link) -> Result<bool, Error> {
    let k = f.constants;
    let mut form = GammaForm {
        two: k.zero(),
        pi: 0,
        gammas: Vec::new(),
    };
    if !form.include(k, &statement(k, link.theorem, &link.parameters)?.value, 1)? {
        return Ok(false);
    }
    if let Limit::Theorem(theorem, parameters) = &link.limit
        && !form.include(k, &statement(k, *theorem, parameters)?.value, -1)?
    {
        return Ok(false);
    }
    // Π_m q(m)^e has the limit Γ(β)^(-e) for q = n + β.
    for (factor, exponent) in &link.product.factors {
        if factor.degree() != Some(1) {
            return Ok(false);
        }
        form.push(&factor.coefficient(k, 0), -exponent);
    }
    form.halve(k)?;
    Ok(form.gammas.is_empty() && form.pi == 0 && k.is_zero(&form.two))
}
