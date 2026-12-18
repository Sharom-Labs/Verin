//! Propose a Newton multiplier and a small rectangle. Only the exact
//! contraction replay authorizes a positive verdict; the isolator's
//! winding counts can be used to propose a smaller rectangle.
use crate::checkers::solutions::{
    attempt,
    witness::{pack, proposal},
};
use crate::core::{
    gaussian::Gaussian,
    isolation::{
        Interval,
        complex::{Newton, Rectangle, isolate},
        contains,
    },
};
use cedar_arithmetic::{ArithmeticError, Integer, Rational as Q};
use cedar_execution::Run;
use cedar_kernel::{Ctx, Error};
use cedar_polynomials::{ComplexBox, IntegerPolynomial as Poly, RationalPolynomial};

fn midpoint(a: &Q, b: &Q, run: &Run) -> Result<Q, ArithmeticError> {
    a.add(b, run)?
        .divide(&Q::from_integer(Integer::from_i64(2)), run)
}

fn center(a: &ComplexBox, run: &Run) -> Result<Gaussian, ArithmeticError> {
    Ok(Gaussian {
        real: midpoint(&a.real_lower, &a.real_upper, run)?,
        imaginary: midpoint(&a.imaginary_lower, &a.imaginary_upper, run)?,
    })
}

fn jet(p: &Poly, c: &Gaussian, run: &Run) -> Result<(Gaussian, Gaussian), ArithmeticError> {
    let mut value = Gaussian::ZERO;
    let mut derivative = Gaussian::ZERO;
    for coeff in p.coefficients().iter().rev() {
        derivative = derivative.multiply(c, run)?.add(&value, run)?;
        value = value
            .multiply(c, run)?
            .add(&Gaussian::real(Q::from_integer(coeff.clone())), run)?;
    }
    Ok((value, derivative))
}

fn suggest(p: &Poly, a: &ComplexBox, run: &Run) -> Result<Newton, ArithmeticError> {
    let center = center(a, run)?;
    let (_, derivative) = jet(p, &center, run)?;
    let width = a.real_upper.subtract(&a.real_lower, run)?;
    let height = a.imaginary_upper.subtract(&a.imaginary_lower, run)?;
    Ok(Newton {
        center,
        radius: width
            .min(height)
            .divide(&Q::from_integer(Integer::from_i64(3)), run)?,
        step: derivative.reciprocal(run)?,
    })
}

// A rectangle narrowed by bisection can still put the root near an edge.
// Recenter with rounded rational Newton iterates; neither convergence nor
// the rounding direction is used by the checker.
fn snap(q: &Q, bits: u64, run: &Run) -> Result<Q, ArithmeticError> {
    let (n, _) = q
        .numerator()
        .shift_left(bits)
        .divide_floor(q.denominator(), run)?;
    Q::new(n, Integer::ONE.shift_left(bits), run)
}

fn recenter(p: &Poly, a: &ComplexBox, bits: u64, run: &Run) -> Result<ComplexBox, ArithmeticError> {
    let mut c = center(a, run)?;
    for _ in 0..3 {
        let (v, d) = jet(p, &c, run)?;
        let next = c.subtract(&v.multiply(&d.reciprocal(run)?, run)?, run)?;
        c = Gaussian {
            real: snap(&next.real, bits + 8, run)?,
            imaginary: snap(&next.imaginary, bits + 8, run)?,
        };
    }
    let h = Q::new(Integer::ONE, Integer::ONE.shift_left(bits), run)?;
    Ok(ComplexBox {
        real_lower: c.real.subtract(&h, run)?,
        real_upper: c.real.add(&h, run)?,
        imaginary_lower: c.imaginary.subtract(&h, run)?,
        imaginary_upper: c.imaginary.add(&h, run)?,
    })
}

pub(super) fn valid(a: &ComplexBox) -> bool {
    a.real_lower < a.real_upper
        && a.imaginary_lower < a.imaginary_upper
        && (a.imaginary_lower > Q::ZERO || a.imaginary_upper < Q::ZERO)
}

fn rectangle(a: &ComplexBox) -> Rectangle {
    Rectangle {
        re: Interval {
            lo: a.real_lower.clone(),
            hi: a.real_upper.clone(),
        },
        im: Interval {
            lo: a.imaginary_lower.clone(),
            hi: a.imaginary_upper.clone(),
        },
    }
}

pub(super) fn singleton(
    ctx: &Ctx<'_>,
    p: &Poly,
    original: &ComplexBox,
) -> Result<Option<ComplexBox>, Error> {
    if !matches!(p.degree(), Some(1..=48)) || !valid(original) {
        return Ok(None);
    }
    let mut lits = Vec::new();
    let terms = pack(&RationalPolynomial::from_integer_polynomial(p), &mut lits);
    let run = ctx.run();
    let enclosing = rectangle(original);
    let replay = |a: &ComplexBox| -> Result<bool, Error> {
        let area = rectangle(a);
        if !valid(a)
            || (a != original
                && (attempt(contains(&enclosing.re, &area.re, run))? != Some(true)
                    || attempt(contains(&enclosing.im, &area.im, run))? != Some(true)))
        {
            return Ok(false);
        }
        let Some(hint) = attempt(suggest(p, a, run))? else {
            return Ok(false);
        };
        Ok(attempt(isolate(&terms, &area, &hint, &lits, run))? == Some(true))
    };
    if replay(original)? {
        return Ok(Some(original.clone()));
    }
    for bits in [12, 24, 48, 96] {
        if let Some(a) = attempt(recenter(p, original, bits, run))?
            && replay(&a)?
        {
            return Ok(Some(a));
        }
    }
    for bits in [12, 24, 48, 96] {
        let Some(a) = proposal(p.refine_complex_root(original, bits, run))? else {
            return Ok(None);
        };
        if replay(&a)? {
            return Ok(Some(a));
        }
    }
    Ok(None)
}
