//! An independent tie test. For p of degree n use the unordered pair sums
//! (degree n(n−1)/2), without the diagonal or a Sylvester determinant.
//! Newton sums give this polynomial even when some sums coincide. The
//! conjugate of each nonreal root is a different root, so 2 Re z occurs.
use super::internal;
use cedar_arithmetic::Integer;
use cedar_kernel::{Ctx, Error};
use cedar_polynomials::{ComplexBox, IntegerPolynomial as Poly};

fn pair_sums(ctx: &Ctx<'_>, p: &Poly) -> Result<Poly, Error> {
    let run = ctx.run();
    let n = p.degree().unwrap_or(0);
    let m = n * n.saturating_sub(1) / 2;
    // Scale each root by the leading coefficient a, making it integral.
    let a = p.leading_coefficient();
    let mut scale = Integer::ONE;
    let mut monic = vec![Integer::ONE];
    for i in 1..=n {
        monic.push(p.coefficient(n - i).multiply(&scale, run)?);
        scale = scale.multiply(&a, run)?;
    }
    let mut powers = vec![Integer::from_i64(n as i64)];
    let mut sums = vec![Integer::ZERO];
    let mut coefficients = vec![Integer::ONE];
    let mut binomial = vec![Integer::ONE];
    for k in 1..=m {
        run.check()?;
        let index = Integer::from_i64(k as i64);
        let mut s = Integer::ZERO;
        for j in 1..=n.min(k) {
            s = s.subtract(&monic[j].multiply(if j == k { &index } else { &powers[k - j] }, run)?);
        }
        powers.push(s);
        // 2 Σ_{i<j}(r_i+r_j)^k = Σ C(k,j) s_j s_{k-j} − 2^k s_k.
        binomial.push(Integer::ONE);
        for j in (1..k).rev() {
            binomial[j] = binomial[j].add(&binomial[j - 1]);
        }
        let mut sum = powers[k].shift_left(k as u64).negate();
        for j in 0..=k {
            sum = sum.add(
                &powers[j]
                    .multiply(&powers[k - j], run)?
                    .multiply(&binomial[j], run)?,
            );
        }
        sums.push(sum.divide_floor(&Integer::from_i64(2), run)?.0);
        let mut c = Integer::ZERO;
        for j in 0..k {
            c = c.subtract(&coefficients[j].multiply(&sums[k - j], run)?);
        }
        coefficients.push(c.divide_floor(&index, run)?.0);
    }
    coefficients.reverse();
    let mut power = Integer::ONE;
    for c in &mut coefficients {
        *c = c.multiply(&power, run)?;
        power = power.multiply(&a, run)?;
    }
    Poly::new(coefficients)
        .primitive_part(run)
        .map_err(Into::into)
}

/// The two doubled real parts belong to the same open interval. If that
/// interval holds just one distinct root of the product, they coincide.
pub fn equal(
    ctx: &Ctx<'_>,
    p: &Poly,
    a: &ComplexBox,
    q: &Poly,
    b: &ComplexBox,
) -> Result<bool, Error> {
    let run = ctx.run();
    let mut sums = pair_sums(ctx, p)?;
    if p != q {
        sums = sums.multiply(&pair_sums(ctx, q)?, run)?;
    }
    let sums = sums.square_free_part(run).map_err(internal)?;
    let (mut a, mut b) = (a.clone(), b.clone());
    for bits in [16, 32, 64, 128, 256, 512, 1024, 2048] {
        if a.real_upper <= b.real_lower || b.real_upper <= a.real_lower {
            return Ok(false);
        }
        let l = (&a.real_lower).min(&b.real_lower);
        let r = (&a.real_upper).max(&b.real_upper);
        if sums
            .real_root_count(Some(&l.add(l, run)?), Some(&r.add(r, run)?), run)
            .map_err(internal)?
            == Some(1)
        {
            return Ok(true);
        }
        a = p.refine_complex_root(&a, bits, run).map_err(internal)?;
        b = q.refine_complex_root(&b, bits, run).map_err(internal)?;
    }
    Ok(false)
}

/// Check (X−Y)·s(X+Y) in (p(X),p(Y)). This verifies the proposed
/// projection polynomial without trusting Newton sums or dividing by a
/// possibly zero difference. Only nonreal conjugates use the conclusion.
fn projects(ctx: &Ctx<'_>, p: &Poly, s: &Poly) -> Result<bool, Error> {
    use crate::checkers::solutions::{
        attempt,
        witness::{combination, pack},
    };
    use crate::core::{
        closed::{Kind, Op},
        solutions::{horner, residual, substitute},
    };
    use cedar_polynomials::RationalPolynomial as P;
    let run = ctx.run();
    let mut lits = vec![cedar_arithmetic::Rational::ONE.negate()];
    let mut tree = |p: &Poly| {
        let a = pack(&P::from_integer_polynomial(p), &mut lits);
        attempt(horner(&a, true, &lits, run))
    };
    let (Some(h), Some(k)) = (tree(p)?, tree(s)?) else {
        return Ok(false);
    };
    let bin = |op, l, r| Kind::Binary(op, Box::new(l), Box::new(r));
    let sum = bin(Op::Add, Kind::Atom(0), Kind::Atom(1));
    let diff = bin(
        Op::Add,
        Kind::Atom(0),
        bin(Op::Multiply, Kind::Literal(0), Kind::Atom(1)),
    );
    let d = bin(Op::Multiply, diff, substitute(&k.tree, &[sum]));
    let other = substitute(&h.tree, &[Kind::Atom(1)]);
    let Some(c) = combination(ctx, 2, &d, vec![h.tree, other], &mut lits)? else {
        return Ok(false);
    };
    Ok(attempt(residual(2, d, c, &lits, run))? == Some(true))
}

/// Secondary order inside a certified projection. Unlike the search
/// above, use only the original enclosures. This implication alone cannot
/// verify the winding/count premise for the two rectangles.
pub(super) fn transition(
    ctx: &Ctx<'_>,
    p: &Poly,
    a: &ComplexBox,
    q: &Poly,
    b: &ComplexBox,
) -> Result<bool, Error> {
    use crate::checkers::solutions::attempt;
    use crate::core::isolation::{Interval, separated};
    use cedar_arithmetic::Rational as Q;
    if !matches!(p.degree(), Some(2..=5))
        || !matches!(q.degree(), Some(2..=5))
        || a.imaginary_lower <= Q::ZERO
        || b.imaginary_upper >= Q::ZERO
    {
        return Ok(false);
    }
    let run = ctx.run();
    let first = Interval {
        lo: a.imaginary_lower.clone(),
        hi: a.imaginary_upper.clone(),
    };
    let second = Interval {
        lo: b.imaginary_upper.negate(),
        hi: b.imaginary_lower.negate(),
    };
    if attempt(separated(&first, &second, run))? != Some(true) {
        return Ok(false);
    }
    let mut s = pair_sums(ctx, p)?;
    if p != q {
        s = s.multiply(&pair_sums(ctx, q)?, run)?;
    }
    let s = s.square_free_part(run).map_err(internal)?;
    let l = (&a.real_lower).min(&b.real_lower);
    let r = (&a.real_upper).max(&b.real_upper);
    let hull = Interval {
        lo: l.add(l, run)?,
        hi: r.add(r, run)?,
    };
    Ok(super::real::singleton(ctx, &s, &hull)?
        && projects(ctx, p, &s)?
        && (p == q || projects(ctx, q, &s)?))
}
