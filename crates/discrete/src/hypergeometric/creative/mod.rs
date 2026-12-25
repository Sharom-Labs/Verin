//! Direct creative telescoping with a bounded linear ansatz in Q[n,k].
//!
//! Use a common term G(n,k): take each numerator factorial at the first
//! shift and each denominator factorial at the last shift. Then the
//! original terms at each shift are G*P_i with polynomial P_i. For the
//! index shift G(n,k+1)/G(n,k) = A(n,k)/B(n,k), solve
//!
//!   sum_i C_i(n) P_i(n,k) = A(n,k) X(n,k+1) - B(n,k-1) X(n,k).
//!
//! The rational certificate against the last summand is B(n,k-1)*X/P_r.
//! Its flux is evaluated as G*B(n,k-1)*X, even at zeros of P_r. Replay
//! reconstructs the ratios and checks the identity without searching.

mod closed;
mod linear;
mod parametric;
mod term;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, ErrorKind, Expr, NodeView, Rational};
use verin_polynomials::{
    Monomial, MonomialOrder, MultivariateRationalPolynomial as Poly, PolynomialError,
};

use crate::{div, int};

use super::term::integer;
use term::{Affine, Term};

const ORDER: MonomialOrder = MonomialOrder::Lexicographic;
const MAX_ORDER: usize = 2;
const MAX_REC_DEGREE: u32 = 5;
const MAX_X_N: u32 = 11;
const MAX_X_K: u32 = 8;

fn polynomial_error(e: PolynomialError) -> Error {
    match e {
        PolynomialError::Undecided => Error::new(ErrorKind::SolutionNotFound, e.to_string()),
        PolynomialError::Interrupted(i) => i.into(),
        _ => Error::new(
            ErrorKind::Internal,
            "invalid creative-telescoping polynomial",
        ),
    }
}

fn make(ctx: &Ctx<'_>, terms: Vec<(Monomial, Rational)>) -> Result<Poly, Error> {
    Poly::new(2, ORDER, terms, ctx.run()).map_err(polynomial_error)
}

fn zero() -> Poly {
    Poly::zero(2, ORDER)
}

fn monomial(n: u32, k: u32) -> Monomial {
    Monomial::from_slice(&[n, k])
}

fn constant(ctx: &Ctx<'_>, q: Rational) -> Result<Poly, Error> {
    make(ctx, vec![(monomial(0, 0), q)])
}

fn affine(ctx: &Ctx<'_>, [c, n, k]: Affine) -> Result<Poly, Error> {
    make(
        ctx,
        vec![
            (monomial(0, 0), integer(c)),
            (monomial(1, 0), integer(n)),
            (monomial(0, 1), integer(k)),
        ],
    )
}

fn mul(ctx: &Ctx<'_>, a: &Poly, b: &Poly) -> Result<Poly, Error> {
    a.multiply(b, ctx.run()).map_err(polynomial_error)
}

fn add(ctx: &Ctx<'_>, a: &Poly, b: &Poly) -> Result<Poly, Error> {
    a.add(b, ctx.run()).map_err(polynomial_error)
}

fn scale_monomial(ctx: &Ctx<'_>, p: &Poly, n: u32, k: u32, q: &Rational) -> Result<Poly, Error> {
    p.multiply_by_term(&monomial(n, k), q, ctx.run())
        .map_err(polynomial_error)
}

fn degree(p: &Poly, axis: usize) -> u32 {
    p.terms()
        .iter()
        .map(|(m, _)| m.exponents()[axis])
        .max()
        .unwrap_or(0)
}

fn shift(ctx: &Ctx<'_>, p: &Poly, axis: usize, amount: i64) -> Result<Poly, Error> {
    let mut terms = Vec::new();
    for (m, q) in p.terms() {
        let d = m.exponents()[axis];
        let mut binomial = 1i64;
        for j in 0..=d {
            let power = integer(amount).power(i64::from(d - j), ctx.run())?;
            terms.push((
                m.with_exponent(axis, j),
                q.multiply(&integer(binomial).multiply(&power, ctx.run())?, ctx.run())?,
            ));
            if j < d {
                binomial = binomial * i64::from(d - j) / i64::from(j + 1);
            }
        }
    }
    Poly::new(p.variable_count(), p.order(), terms, ctx.run()).map_err(polynomial_error)
}

struct Ratios {
    p: Vec<Poly>,
    a: Poly,
    b_previous: Poly,
}

impl Ratios {
    fn read(ctx: &Ctx<'_>, t: &Term, order: usize) -> Result<Self, Error> {
        let r = order as i64;
        let mut p = (0..=r)
            .map(|i| constant(ctx, t.step_n.power(i, ctx.run())?))
            .collect::<Result<Vec<_>, _>>()?;
        let mut a = constant(ctx, t.step_k.clone())?;
        let mut b = constant(ctx, Rational::ONE)?;
        for &([c, n, k], m) in &t.affine {
            for j in 1..=r * n {
                let factor = affine(ctx, [c + j, n, k])?;
                for (i, item) in p.iter_mut().enumerate() {
                    if (m > 0) == (j <= i as i64 * n) {
                        for _ in 0..m.unsigned_abs() {
                            *item = mul(ctx, item, &factor)?;
                        }
                    }
                }
            }
            match (k, m > 0) {
                (-1, false) if m < 0 => {
                    let factor = affine(ctx, [c + r * n, n, k])?;
                    for _ in 0..m.unsigned_abs() {
                        a = mul(ctx, &a, &factor)?;
                    }
                }
                (1, true) => {
                    let factor = affine(ctx, [c + 1, n, k])?;
                    for _ in 0..m.unsigned_abs() {
                        a = mul(ctx, &a, &factor)?;
                    }
                }
                (1, false) => {
                    let factor = affine(ctx, [c + r * n, n, k])?;
                    for _ in 0..m.unsigned_abs() {
                        b = mul(ctx, &b, &factor)?;
                    }
                }
                _ => {}
            }
        }
        for (i, term) in p.iter_mut().enumerate() {
            *term = mul(ctx, term, &shift(ctx, &t.prefactor, 0, i as i64)?)?;
        }
        Ok(Self {
            p,
            a,
            b_previous: b,
        })
    }

    fn delta(&self, ctx: &Ctx<'_>, x: &Poly) -> Result<Poly, Error> {
        let next = mul(ctx, &self.a, &shift(ctx, x, 1, 1)?)?;
        let previous = mul(ctx, &self.b_previous, x)?;
        next.subtract(&previous, ctx.run())
            .map_err(polynomial_error)
    }

    fn valid(&self, ctx: &Ctx<'_>, proof: &Proof) -> Result<bool, Error> {
        let mut lhs = zero();
        if proof.c.len() != self.p.len()
            || proof.c.last().is_none_or(Poly::is_zero)
            || proof.c.iter().any(|p| degree(p, 1) != 0)
        {
            return Ok(false);
        }
        for (c, p) in proof.c.iter().zip(&self.p) {
            lhs = add(ctx, &lhs, &mul(ctx, c, p)?)?;
        }
        Ok(lhs == self.delta(ctx, &proof.x)?)
    }
}

struct Proof {
    c: Vec<Poly>,
    x: Poly,
}

fn search(ctx: &Ctx<'_>, ratios: &Ratios) -> Result<Option<Proof>, Error> {
    let top_k = ratios.p.iter().map(|p| degree(p, 1)).max().unwrap_or(0);
    let top_n = ratios.p.iter().map(|p| degree(p, 0)).max().unwrap_or(0);
    let delta_k = degree(&ratios.a, 1).max(degree(&ratios.b_previous, 1));
    // Allow leading cancellation when the two shift factors have matching
    // k-degree. Higher-degree homogeneous witnesses are not searched.
    let x_k = (top_k + 1).saturating_sub(delta_k).min(MAX_X_K);
    let mut delta = Vec::new();
    for k in 0..=x_k {
        delta.push(
            ratios
                .delta(ctx, &make(ctx, vec![(monomial(0, k), Rational::ONE)])?)?
                .negate(),
        );
    }
    for d in 0..=MAX_REC_DEGREE {
        let x_n = (top_n + d).min(MAX_X_N);
        let powers: Vec<_> = (0..=x_n)
            .flat_map(|n| (0..=x_k).map(move |k| (n, k)))
            .collect();
        let mut columns = Vec::new();
        for &(n, k) in &powers {
            columns.push(scale_monomial(
                ctx,
                &delta[k as usize],
                n,
                0,
                &Rational::ONE,
            )?);
        }
        for p in &ratios.p {
            for n in 0..=d {
                columns.push(scale_monomial(ctx, p, n, 0, &Rational::ONE)?);
            }
        }
        let Some(solution) = linear::relation(ctx, &columns, d as usize + 1)? else {
            continue;
        };
        let (x, c) = solution.split_at(powers.len());
        let x = make(
            ctx,
            powers
                .into_iter()
                .zip(x)
                .map(|((n, k), q)| (monomial(n, k), q.clone()))
                .collect(),
        )?;
        let c = c
            .chunks_exact(d as usize + 1)
            .map(|chunk| {
                make(
                    ctx,
                    chunk
                        .iter()
                        .enumerate()
                        .map(|(n, q)| (monomial(n as u32, 0), q.clone()))
                        .collect(),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let proof = Proof { c, x };
        if ratios.valid(ctx, &proof)? {
            return Ok(Some(proof));
        }
    }
    Ok(None)
}

fn expression(ctx: &Ctx<'_>, p: &Poly, n: Expr, k: Expr) -> Result<Expr, Error> {
    let mut sum = int(ctx, 0)?;
    for (m, c) in p.terms() {
        let [i, j] = m.exponents() else {
            unreachable!()
        };
        let nm = ctx.power(n, int(ctx, i64::from(*i))?)?;
        let km = ctx.power(k, int(ctx, i64::from(*j))?)?;
        let term = ctx.multiply(ctx.rational(c.clone())?, ctx.multiply(nm, km)?)?;
        sum = ctx.add(sum, term)?;
    }
    Ok(sum)
}

// Read only the generated polynomial language, with a degree budget. This
// is not an invocation of the search or the expression simplifier.
fn read_poly(
    ctx: &Ctx<'_>,
    e: Expr,
    n: Expr,
    k: Expr,
    fuel: &mut usize,
) -> Result<Option<Poly>, Error> {
    if *fuel == 0 {
        return Ok(None);
    }
    *fuel -= 1;
    if e == n {
        return affine(ctx, [0, 1, 0]).map(Some);
    }
    if e == k {
        return affine(ctx, [0, 0, 1]).map(Some);
    }
    if let Some(q) = crate::rational(ctx, e)? {
        return constant(ctx, q).map(Some);
    }
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e)?
    else {
        return Ok(None);
    };
    if function == B::Add.id() || function == B::Multiply.id() {
        let product = function == B::Multiply.id();
        let mut result = constant(ctx, integer(i64::from(product)))?;
        for &arg in arguments {
            let Some(p) = read_poly(ctx, arg, n, k, fuel)? else {
                return Ok(None);
            };
            if product
                && (degree(&result, 0) + degree(&p, 0) > MAX_X_N
                    || degree(&result, 1) + degree(&p, 1) > MAX_X_K)
            {
                return Ok(None);
            }
            result = if product {
                mul(ctx, &result, &p)?
            } else {
                add(ctx, &result, &p)?
            };
        }
        return Ok(Some(result));
    }
    if function == B::Power.id()
        && let &[base, exp] = arguments
        && let NodeView::Integer(exp) = ctx.view(exp)?
        && let Some(exp) = exp
            .to_i64()
            .filter(|&d| (1..=i64::from(MAX_X_N)).contains(&d))
        && (base == n || base == k)
    {
        let m = if base == n {
            monomial(exp as u32, 0)
        } else {
            monomial(0, exp as u32)
        };
        return make(ctx, vec![(m, Rational::ONE)]).map(Some);
    }
    Ok(None)
}

pub(super) struct Answer {
    pub coefficients: Expr,
    pub certificate: Expr,
    pub solution: Expr,
    pub value: Option<Expr>,
}

fn encode(ctx: &Ctx<'_>, t: &Term, ratios: &Ratios, proof: &Proof) -> Result<Answer, Error> {
    let n = t.parameter;
    let k = ctx.slot(0)?;
    let cs = proof
        .c
        .iter()
        .map(|c| expression(ctx, c, n, k))
        .collect::<Result<Vec<_>, _>>()?;
    let numerator = expression(ctx, &mul(ctx, &ratios.b_previous, &proof.x)?, n, k)?;
    let denominator = expression(ctx, &ratios.p[proof.c.len() - 1], n, k)?;
    Ok(Answer {
        coefficients: ctx.claim_call(B::Tuple, &cs)?,
        certificate: ctx.lambda(1, div(ctx, numerator, denominator)?)?,
        solution: ctx.lambda(1, expression(ctx, &proof.x, n, k)?)?,
        value: None,
    })
}

pub(super) fn sum(ctx: &Ctx<'_>, body: Expr, a: Expr, b: Expr) -> Result<Option<Answer>, Error> {
    if let Some(answer) = parametric::sum(ctx, body, a, b)? {
        return Ok(Some(answer));
    }
    let Some(t) = Term::read(ctx, body, a, b)? else {
        return Ok(None);
    };
    for order in 1..=MAX_ORDER {
        let ratios = Ratios::read(ctx, &t, order)?;
        if let Some(proof) = search(ctx, &ratios)? {
            let mut answer = encode(ctx, &t, &ratios, &proof)?;
            answer.value = closed::value(ctx, &proof, body, b, t.parameter)?;
            return Ok(Some(answer));
        }
    }
    Ok(None)
}

pub(super) fn replay(
    ctx: &Ctx<'_>,
    body: Expr,
    a: Expr,
    b: Expr,
    answer: &Answer,
) -> Result<bool, Error> {
    if matches!(ctx.view(answer.solution)?, NodeView::Call { function, .. } if function == B::Tuple.id())
    {
        return parametric::replay(ctx, body, a, b, answer);
    }
    let Some(t) = Term::read(ctx, body, a, b)? else {
        return Ok(false);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(answer.coefficients)?
    else {
        return Ok(false);
    };
    if function != B::Tuple.id() || !(2..=MAX_ORDER + 1).contains(&arguments.len()) {
        return Ok(false);
    }
    let NodeView::Lambda { arity: 1, body: x } = ctx.view(answer.solution)? else {
        return Ok(false);
    };
    let k = ctx.slot(0)?;
    let Some(x) = read_poly(ctx, x, t.parameter, k, &mut 1200)? else {
        return Ok(false);
    };
    if degree(&x, 0) > MAX_X_N || degree(&x, 1) > MAX_X_K {
        return Ok(false);
    }
    let mut c = Vec::new();
    for &part in arguments {
        let Some(p) = read_poly(ctx, part, t.parameter, k, &mut 120)? else {
            return Ok(false);
        };
        if degree(&p, 0) > MAX_REC_DEGREE {
            return Ok(false);
        }
        c.push(p);
    }
    let ratios = Ratios::read(ctx, &t, c.len() - 1)?;
    let proof = Proof { c, x };
    Ok(ratios.valid(ctx, &proof)?
        && encode(ctx, &t, &ratios, &proof)?.certificate == answer.certificate
        && closed::value(ctx, &proof, body, b, t.parameter)? == answer.value)
}
