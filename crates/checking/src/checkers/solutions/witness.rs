//! Search only. The Rust polynomial library supplies Euclidean and
//! Gröbner witnesses. The extracted checker trusts neither algorithm.
use crate::core::{
    claim::Ring,
    closed::{Kind, Op},
    reading,
    solutions::{Coeffs, Combination, Witness},
};
use verin_arithmetic::{Integer, Rational};
use verin_execution::Run;
use verin_kernel::{Ctx, Error};
use verin_polynomials::{
    MultivariateRationalPolynomial as Q, PolynomialError, RationalPolynomial as P,
};

pub(in crate::checkers) fn proposal<T>(
    result: Result<T, PolynomialError>,
) -> Result<Option<T>, Error> {
    match result {
        Ok(t) => Ok(Some(t)),
        Err(PolynomialError::Interrupted(i)) => Err(i.into()),
        Err(_) => Ok(None),
    }
}
fn slot(lits: &mut Vec<Rational>, q: Rational) -> usize {
    let i = lits.len();
    lits.push(q);
    i
}
pub(in crate::checkers) fn pack(p: &P, lits: &mut Vec<Rational>) -> Coeffs {
    let mut out = Coeffs::Last(slot(lits, p.leading_coefficient()));
    for c in p.coefficients().iter().rev().skip(1) {
        out = Coeffs::More(slot(lits, c.clone()), Box::new(out));
    }
    out
}
pub(in crate::checkers) fn euclid(
    q: &Q,
    lits: &mut Vec<Rational>,
    run: &Run,
) -> Result<Witness, PolynomialError> {
    bezout(dense(q)?, lits, run)
}
pub(in crate::checkers) fn dense(q: &Q) -> Result<P, PolynomialError> {
    let Some(n @ 0..=48) = q.total_degree() else {
        return Err(PolynomialError::Undecided);
    };
    let mut coeffs = vec![Rational::ZERO; n as usize + 1];
    for (m, c) in q.terms() {
        coeffs[m.exponents()[0] as usize] = c.clone();
    }
    Ok(P::new(coeffs))
}
pub(in crate::checkers) fn bezout(
    p: P,
    lits: &mut Vec<Rational>,
    run: &Run,
) -> Result<Witness, PolynomialError> {
    let d = p.derivative(run)?;
    let (mut g, mut h) = (p.clone(), d.clone());
    let one = P::constant(Rational::ONE);
    let (mut s, mut t, mut u, mut v) = (one.clone(), P::zero(), P::zero(), one);
    while !h.is_zero() {
        let (k, r) = g.divide_with_remainder(&h, run)?;
        (g, h) = (h, r);
        let ns = s.subtract(&k.multiply(&u, run)?, run)?;
        let nt = t.subtract(&k.multiply(&v, run)?, run)?;
        (s, t, u, v) = (u, v, ns, nt);
    }
    let a = p.divide_exact(&g, run)?;
    let b = d.divide_exact(&g, run)?;
    Ok(Witness {
        p: pack(&p, lits),
        g: pack(&g, lits),
        a: pack(&a, lits),
        b: pack(&b, lits),
        s: pack(&s, lits),
        t: pack(&t, lits),
    })
}
pub(in crate::checkers) fn polynomial(
    ctx: &Ctx<'_>,
    width: usize,
    e: &Kind,
    lits: &[Rational],
) -> Result<Option<Q>, Error> {
    let Some(Some(f)) = super::attempt(reading::read(&Ring(width), e, lits, ctx.run()))? else {
        return Ok(None);
    };
    if !f.numerator.imaginary.is_zero()
        || !f.denominator.imaginary.is_zero()
        || !matches!(f.denominator.real.terms(),[(m,c)] if m.total_degree()==0 && c==&Rational::ONE)
    {
        return Ok(None);
    }
    Ok(Some(f.numerator.real))
}
fn cofactors(target: &Q, generators: &[Q], run: &Run) -> Result<Vec<Q>, PolynomialError> {
    // A single defining relation already forms a Gröbner basis. In
    // particular, no Buchberger search is needed for one radical.
    if generators.len() == 1 {
        let (qs, r) = target.reduce(generators, run)?;
        return if r.is_zero() {
            Ok(qs)
        } else {
            Err(PolynomialError::Undecided)
        };
    }
    let gb = Q::groebner_basis_with_cofactors(generators, run)?;
    let (qs, r) = target.reduce(&gb.basis, run)?;
    if !r.is_zero() {
        return Err(PolynomialError::Undecided);
    }
    let mut result = vec![Q::zero(target.variable_count(), target.order()); generators.len()];
    for (q, row) in qs.iter().zip(&gb.cofactors) {
        for (c, a) in result.iter_mut().zip(row) {
            *c = c.add(&q.multiply_schoolbook(a, run)?, run)?;
        }
    }
    Ok(result)
}
fn binary(op: Op, a: Kind, b: Kind) -> Kind {
    Kind::Binary(op, Box::new(a), Box::new(b))
}
fn tree(q: &Q, lits: &mut Vec<Rational>, zero: usize) -> Option<Kind> {
    if q.term_count() > 32 {
        return None;
    }
    let mut e = Kind::Literal(zero);
    for (m, c) in q.terms() {
        let mut term = Kind::Literal(slot(lits, c.clone()));
        for (i, &d) in m.exponents().iter().enumerate() {
            if d > 0 {
                let k = Kind::Literal(slot(
                    lits,
                    Rational::from_integer(Integer::from_i64(i64::from(d))),
                ));
                term = binary(
                    Op::Multiply,
                    term,
                    binary(Op::Power(None), Kind::Atom(i), k),
                );
            }
        }
        e = binary(Op::Add, e, term);
    }
    Some(e)
}
pub(in crate::checkers) fn combination(
    ctx: &Ctx<'_>,
    width: usize,
    r: &Kind,
    gs: Vec<Kind>,
    lits: &mut Vec<Rational>,
) -> Result<Option<Combination>, Error> {
    if width > 16 || gs.len() > 12 {
        return Ok(None);
    }
    let Some(target) = polynomial(ctx, width, r, lits)? else {
        return Ok(None);
    };
    let zero = slot(lits, Rational::ZERO);
    let mut sum = Combination::Zero(zero);
    // Stage 3 checks strict atom coverage in both directions.
    let mut pending = vec![r];
    let mut seen = vec![false; width];
    while let Some(e) = pending.pop() {
        match e {
            Kind::Atom(i) => seen[*i] = true,
            Kind::Binary(_, a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            _ => (),
        }
    }
    for (i, present) in seen.into_iter().enumerate() {
        if present {
            sum = Combination::Pad(i, Box::new(sum));
        }
    }
    if target.is_zero() {
        return Ok(Some(sum));
    }
    if gs.is_empty() {
        return Ok(None);
    }
    let mut polys = Vec::new();
    for g in &gs {
        let Some(p) = polynomial(ctx, width, g, lits)? else {
            return Ok(None);
        };
        polys.push(p);
    }
    let Some(qs) = proposal(cofactors(&target, &polys, ctx.run()))? else {
        return Ok(None);
    };
    for (g, q) in gs.into_iter().zip(qs) {
        if !q.is_zero() {
            let Some(t) = tree(&q, lits, zero) else {
                return Ok(None);
            };
            sum = Combination::Plus(g, t, Box::new(sum));
        }
    }
    Ok(Some(sum))
}
