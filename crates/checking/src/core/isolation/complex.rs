//! Exact contraction test. The proposal supplies a center, an inner
//! radius and a Newton multiplier. It supplies neither a root nor a count.
use super::{Check, Coeffs, Gaussian, Interval, No, Q, Run, less};

pub(crate) struct Rectangle {
    pub re: Interval,
    pub im: Interval,
}

pub(crate) struct Newton {
    pub center: Gaussian,
    pub radius: Q,
    pub step: Gaussian,
}

fn norm(z: &Gaussian, run: &Run) -> Check<Q> {
    Ok(z.real.abs().add(&z.imaginary.abs(), run)?)
}

struct Jet {
    value: Gaussian,
    slope: Gaussian,
    error: Q,
}

// For x,y in the outer disk, |p(x)-p(y)-slope*(x-y)| ≤ error*|x-y|.
// For p = a + X*q this error grows by at most
// |center|*error(q) + 2*outer*(|slope(q)| + error(q)).
fn horner(p: &Coeffs, c: &Gaussian, cn: &Q, twice: &Q, lits: &[Q], run: &Run) -> Check<Jet> {
    match p {
        Coeffs::Last(i) if *i < lits.len() => Ok(Jet {
            value: Gaussian::real(lits[*i].clone()),
            slope: Gaussian::ZERO,
            error: Q::ZERO,
        }),
        Coeffs::More(i, tail) if *i < lits.len() => {
            let t = horner(tail, c, cn, twice, lits, run)?;
            let value = Gaussian::real(lits[*i].clone()).add(&c.multiply(&t.value, run)?, run)?;
            let slope = t.value.add(&c.multiply(&t.slope, run)?, run)?;
            let first = cn.multiply(&t.error, run)?;
            let second = twice.multiply(&norm(&t.slope, run)?.add(&t.error, run)?, run)?;
            let error = first.add(&second, run)?;
            Ok(Jet {
                value,
                slope,
                error,
            })
        }
        _ => Err(No),
    }
}

fn fits(center: &Q, radius: &Q, a: &Interval, run: &Run) -> Check<bool> {
    let lo = center.subtract(radius, run)?;
    let hi = center.add(radius, run)?;
    if !less(&a.lo, &lo, run)? {
        return Ok(false);
    }
    less(&hi, &a.hi, run)
}

pub(crate) fn isolate(
    p: &Coeffs,
    a: &Rectangle,
    hint: &Newton,
    lits: &[Q],
    run: &Run,
) -> Check<bool> {
    let r = &hint.radius;
    let c = &hint.center;
    if !less(&Q::ZERO, r, run)? {
        return Ok(false);
    }
    if !fits(&c.real, r, &a.re, run)? || !fits(&c.imaginary, r, &a.im, run)? {
        return Ok(false);
    }
    let outer =
        a.re.hi
            .subtract(&a.re.lo, run)?
            .add(&a.im.hi.subtract(&a.im.lo, run)?, run)?;
    let twice = outer.add(&outer, run)?;
    let j = horner(p, c, &norm(c, run)?, &twice, lits, run)?;
    let linear = Gaussian::ONE.subtract(&hint.step.multiply(&j.slope, run)?, run)?;
    let defect = norm(&linear, run)?.add(&norm(&hint.step, run)?.multiply(&j.error, run)?, run)?;
    if !less(&defect.add(&defect, run)?, &Q::ONE, run)? {
        return Ok(false);
    }
    let drift = norm(&hint.step.multiply(&j.value, run)?, run)?;
    less(&drift.add(&drift, run)?, r, run)
}
