//! One transcendental monomial over Q(x). The only special irreducible
//! factor is t itself in the exponential case. Split off its principal
//! part before reducing the normal denominator.
use super::*;
use crate::build::Expressible;

pub(super) enum Decision<T> {
    Elementary(T),
    NonElementary(Obstruction),
    Unsupported,
}

pub(super) enum Obstruction {
    NormalResidues,
    ExponentialRde { power: i64, degree: usize },
    LimitedLogarithm { power: usize },
    LimitedNormalResidues,
    RationalBaseResidues,
    General(super::general::Obstruction),
}

impl std::fmt::Display for Obstruction {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::General(reason) => write!(f, "{reason}"),
            Self::NormalResidues => f.write_str("A normal-pole residue after differential Hermite reduction varies under the tower derivation; Liouville residues must be constant."),
            Self::ExponentialRde { power, degree } => write!(f, "The Risch differential equation for exponential power {power} has no rational solution: reduction against its polynomial image leaves a nonzero remainder of degree {degree}."),
            Self::LimitedNormalResidues => f.write_str("The limited logarithmic equation requires proportional normal simple-pole parts over the constants; the reduced coefficient and Dlog(argument) are not so proportional."),
            Self::RationalBaseResidues => f.write_str("The limited logarithmic equation leaves a lower rational coefficient with nonzero simple-pole residues, which no rational derivative can have."),
            Self::LimitedLogarithm { power } => write!(f, "The reduced coefficient of logarithm power {power} has a simple-pole part that is not a constant multiple of the logarithmic derivative of the argument."),
        }
    }
}

pub(super) struct Tower<'a, 'c, 'w> {
    pub k: &'a K<'c, 'w>,
    pub b: Builder<'c, 'w>,
    pub h: F,
    pub exp: bool,
    pub lower: Option<&'a super::nested::Lower<'c, 'w>>,
}
impl Tower<'_, '_, '_> {
    fn derive(&self, v: &P) -> Result<P, Error> {
        let k = self.k;
        let mut d = p::map(k, k, v, |c| match self.lower {
            Some(lower) => lower.derive(k, c),
            None => base::derive(k, c),
        })?;
        let dt = Polynomial::monomial(k, self.h.clone(), usize::from(self.exp));
        d = p::add(k, &d, &p::multiply(k, &dt, &p::derivative(k, v)?)?)?;
        Ok(d)
    }

    /// Check all normal residues in the square-free quotient at once.
    /// `Dt` is not the motion of a root of d. At a root the correction
    /// to the ambient derivation is `-Dd / ∂t d` times `∂t`.
    /// Clear ∂t d and (Dd)² from the derivative of a/Dd before reducing
    /// modulo d. Both are units there (square-free, normal d).
    fn moving_residues(&self, a: &P, d: &P, dd: &P) -> Result<bool, Error> {
        let k = self.k;
        let dt = p::derivative(k, d)?;
        let corrected = |f| {
            p::subtract(
                k,
                &p::multiply(k, &dt, &self.derive(f)?)?,
                &p::multiply(k, dd, &p::derivative(k, f)?)?,
            )
        };
        let numerator = p::subtract(
            k,
            &p::multiply(k, &corrected(a)?, dd)?,
            &p::multiply(k, a, &corrected(dd)?)?,
        )?;
        Ok(!p::divide_with_remainder(k, &numerator, d)?.1.is_zero())
    }

    /// For a monic gcd s, Dlog(s) has polynomial part deg(s) h in
    /// an exponential extension. Sum α deg(s) over roots via the trace.
    fn normal(&self, a: &P, d: &P, out: &mut Vec<Expr>) -> Result<Decision<F>, Error> {
        let k = self.k;
        let r = rational::hermite::differential(k, a, d, |v| self.derive(v))?;
        let at = |p| build::polynomial(k, &self.b, p, self.b.variable);
        if !r.numerator.is_zero() {
            out.push(self.b.divide(at(&r.numerator)?, at(&r.denominator)?)?);
        }
        let (extra, proper) = p::divide_with_remainder(k, &r.remaining, &r.squarefree)?;
        if extra.degree_or_zero() > 0 {
            return Ok(Decision::Unsupported);
        }
        let mut c = extra.coefficient(k, 0);
        if proper.is_zero() {
            return Ok(Decision::Elementary(c));
        }
        let dd = self.derive(&r.squarefree)?;
        // For a large square-free denominator, first try the quotient
        // obstruction: no resultant is needed unless all residues are constant.
        if r.squarefree.degree_or_zero() > 12
            && self.moving_residues(&proper, &r.squarefree, &dd)?
        {
            return Ok(Decision::NonElementary(Obstruction::NormalResidues));
        }
        // Test the monic resultant *before* factoring. Its roots are
        // constant iff its coefficients are. Factor over Q, not Q(x).
        use rational::Factoring;
        let q = &crate::field::RationalField { ctx: k.ctx };
        let resultant = rational::logarithm::resultant_in_t(k, &proper, &r.squarefree, &dd)
            .and_then(|v| p::monic(k, &v))?;
        let Some(cs) = k.rational_coefficients(&resultant) else {
            k.check()?;
            if resultant.coefficients().iter().any(|c| !k.is_constant(c)) {
                return Ok(Decision::NonElementary(Obstruction::NormalResidues));
            }
            return Ok(Decision::Unsupported);
        };
        let mut factors = vec![];
        for factor in q.irreducible_factors(&Polynomial::new(q, cs))? {
            factors.push(p::map(q, k, &factor, |c| Ok(k.rational(c)))?);
        }
        for term in rational::logarithm::differential(k, &proper, &r.squarefree, &dd, factors)? {
            if self.exp {
                let neg_trace = term.q.coefficient(k, term.q.degree_or_zero() - 1);
                c = k.add(
                    &c,
                    &k.multiply(
                        &self.h,
                        &k.multiply(&neg_trace, &k.integer(term.s.degree_or_zero() as i64)?)?,
                    )?,
                )?;
            }
            let Some(log) = build::logarithms::term_in_tower(k, &self.b, &term)? else {
                return Ok(Decision::Unsupported);
            };
            out.push(log);
        }
        Ok(Decision::Elementary(c))
    }

    pub(super) fn solve(&self, b: &Builder<'_, '_>, a: &P, d: &P) -> Result<Decision<Expr>, Error> {
        let k = self.k;
        let Partition {
            poly,
            order,
            principal,
            rest,
            normal,
        } = partition(k, a, d, self.exp)?;
        let mut out = vec![];
        let extra = match self.normal(&rest, &normal, &mut out)? {
            Decision::Elementary(extra) => extra,
            Decision::NonElementary(reason) => return Ok(Decision::NonElementary(reason)),
            Decision::Unsupported => return Ok(Decision::Unsupported),
        };
        let mut constant = k.add(&extra, &poly.coefficient(k, 0))?;
        let t = self.b.variable;
        if self.exp {
            for (j, f) in principal
                .coefficients()
                .iter()
                .enumerate()
                .map(|(j, f)| (j as i64 - order as i64, f))
                .chain(
                    poly.coefficients()
                        .iter()
                        .enumerate()
                        .skip(1)
                        .map(|(j, f)| (j as i64, f)),
                )
            {
                if k.is_zero(f) {
                    continue;
                }
                let h = k.multiply(&self.h, &k.integer(j)?)?;
                let solution = match self.lower {
                    Some(lower) => lower.exponential(k, &h, f)?,
                    None => base::exponential(k, &h, f)?,
                };
                let y = match solution {
                    Some(Ok(y)) => y,
                    Some(Err(degree)) => {
                        return Ok(Decision::NonElementary(Obstruction::ExponentialRde {
                            power: j,
                            degree,
                        }));
                    }
                    None => return Ok(Decision::Unsupported),
                };
                out.push(
                    b.multiply(&[k.expression(&self.b, &y)?, b.ctx.power(t, b.integer(j)?)?])?,
                );
            }
        } else {
            let mut y = vec![k.zero(); poly.degree_or_zero() + 2];
            for j in (1..=poly.degree_or_zero()).rev() {
                let n = k.integer((j + 1) as i64)?;
                let f = k.subtract(
                    &poly.coefficient(k, j),
                    &k.multiply(&self.h, &k.multiply(&n, &y[j + 1])?)?,
                )?;
                let limited = match self.lower {
                    Some(lower) => lower.limited(k, &self.h, &f)?,
                    None => match base::limited(k, &self.h, &f)? {
                        Some(value) => Decision::Elementary(value),
                        None => Decision::NonElementary(Obstruction::LimitedLogarithm { power: j }),
                    },
                };
                let (v, c) = match limited {
                    Decision::Elementary(value) => value,
                    Decision::NonElementary(reason) => return Ok(Decision::NonElementary(reason)),
                    Decision::Unsupported => return Ok(Decision::Unsupported),
                };
                y[j] = v;
                y[j + 1] = k.add(&y[j + 1], &k.divide(&c, &n)?)?;
            }
            constant = k.subtract(&constant, &k.multiply(&self.h, &y[1])?)?;
            out.push(build::polynomial(k, &self.b, &P::new(k, y), t)?);
        }
        let lower = match self.lower {
            Some(lower) => match lower.integrate(b, &constant)? {
                Decision::Elementary(value) => value,
                other => return Ok(other),
            },
            None => match base::integrate(b, &constant)? {
                Some(value) => value,
                None => return Ok(Decision::Unsupported),
            },
        };
        out.push(lower);
        b.add(&out).map(Decision::Elementary)
    }
}

/// Polynomial, special principal part `principal/t^order`, and normal
/// proper fraction `rest/normal`.
pub(super) struct Partition {
    pub poly: P,
    pub order: usize,
    pub principal: P,
    pub rest: P,
    pub normal: P,
}

pub(super) fn partition(k: &K<'_, '_>, a: &P, d: &P, exp: bool) -> Result<Partition, Error> {
    let (a, d) = rational::lowest_terms(k, a, d)?;
    let (poly, rem) = p::divide_with_remainder(k, &a, &d)?;
    let order = if exp {
        d.coefficients().iter().take_while(|c| k.is_zero(c)).count()
    } else {
        0
    };
    let normal = P::new(k, d.coefficients()[order..].to_vec());
    let (principal, rest) = if order == 0 {
        (P::zero(), rem)
    } else {
        let special = P::monomial(k, k.one(), order);
        let (inv, _) = p::half_extended_gcd(k, &normal, &special)?;
        let principal = p::divide_with_remainder(k, &p::multiply(k, &rem, &inv)?, &special)?.1;
        let rest = p::divide_with_remainder(
            k,
            &p::subtract(k, &rem, &p::multiply(k, &principal, &normal)?)?,
            &special,
        )?
        .0;
        (principal, rest)
    };
    Ok(Partition {
        poly,
        order,
        principal,
        rest,
        normal,
    })
}

/// Shared structure test for positive construction and negative evidence.
pub(super) struct Extension {
    pub u: F,
    pub du: F,
    pub fraction: reading::Fraction,
}
pub(super) fn read(
    k: &K<'_, '_>,
    x: Expr,
    e: Expr,
    t: Expr,
    u: Expr,
) -> Result<Option<Extension>, Error> {
    let ctx = k.ctx;
    let mut dep = Dependence::new(t);
    if !reading::parameters(ctx, &mut dep, e)?.is_some_and(|ps| ps.iter().all(|v| *v == x))
        || !reading::parameters(ctx, &mut Dependence::new(x), u)?.is_some_and(|ps| ps.is_empty())
    {
        return Ok(None);
    }

    let u = if u == x {
        k.parameter(0)?
    } else {
        let arg = reading::read(k, &dep, &[x], u)?;
        k.divide(
            &arg.numerator.coefficient(k, 0),
            &arg.denominator.coefficient(k, 0),
        )?
    };
    let du = base::derive(k, &u)?;
    // Structure test: a nonconstant rational has a nonzero logarithmic
    // residue somewhere; no rational primitive has one. A nonconstant
    // rational derivative has a multiple pole or a nonzero polynomial
    // part, so no nonzero integer multiple is a logarithmic derivative.
    if k.is_zero(&du) {
        return Ok(None);
    }
    let fraction = reading::read(k, &dep, &[x], e)?;
    if fraction.denominator.is_zero() {
        return Ok(None);
    }
    Ok(Some(Extension { u, du, fraction }))
}

pub(super) fn integrate(
    b: &Builder<'_, '_>,
    e: Expr,
    t: Expr,
    u: Expr,
    exp: bool,
) -> Result<Option<Expr>, Error> {
    match decide(b, e, t, u, exp)? {
        Decision::Elementary(answer) => Ok(Some(answer)),
        Decision::NonElementary(_) | Decision::Unsupported => Ok(None),
    }
}

pub(super) fn decide(
    b: &Builder<'_, '_>,
    e: Expr,
    t: Expr,
    u: Expr,
    exp: bool,
) -> Result<Decision<Expr>, Error> {
    let ctx = b.ctx;
    let x = b.variable;
    let k = &K::new(ctx, 1);
    let Some(Extension { u, du, fraction: f }) = read(k, x, e, t, u)? else {
        return Ok(Decision::Unsupported);
    };
    let h = if exp { du } else { k.divide(&du, &u)? };
    let real = b.real
        && (exp
            || ctx
                .facts(t)?
                .domain
                .standard
                .contains(verin_kernel::StandardDomain::REALS));
    let tower = Tower {
        k,
        b: Builder {
            ctx,
            variable: t,
            parameters: vec![x],
            real,
        },
        h,
        exp,
        lower: None,
    };
    tower.solve(b, &f.numerator, &f.denominator)
}

/// Over the real open cells of a rational function, its absolute log
/// has the same derivation and transcendence test as the principal
/// log. Use the signed argument only to read the rate; keep `t` as the
/// caller's original absolute logarithm in the constructed primitive.
pub(super) fn decide_absolute(
    b: &Builder<'_, '_>,
    e: Expr,
    t: Expr,
    u: Expr,
) -> Result<Decision<Expr>, Error> {
    if !b
        .ctx
        .facts(b.variable)?
        .domain
        .standard
        .contains(verin_kernel::StandardDomain::REALS)
    {
        return Ok(Decision::Unsupported);
    }
    let Some(signed) = build::logarithms::absolute_argument(b, u)? else {
        return Ok(Decision::Unsupported);
    };
    if signed == u {
        return Ok(Decision::Unsupported);
    }
    match decide(b, e, t, signed, false)? {
        Decision::Elementary(value) => {
            let nonzero = b
                .ctx
                .construct_builtin(B::NotEqual, &[signed, b.integer(0)?])?;
            b.ctx.guarded(value, &[nonzero]).map(Decision::Elementary)
        }
        other => Ok(other),
    }
}
