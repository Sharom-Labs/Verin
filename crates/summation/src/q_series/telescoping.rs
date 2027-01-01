//! `t(k) Σ cⱼ gⱼ(x) = G(k+1) - G(k)` for a q-hypergeometric term `t` with the
//! quotient `ρ(x)`, rational `gⱼ`, and constants `cⱼ`. With `G = y(x) t` this
//! is `ρ(x) y(q x) - y(x) = Σ cⱼ gⱼ(x)`.
//!
//! With `ρ = a/b · c(q x)/c(x)` and `a(x)`, `b(qʰ x)` coprime for all
//! `h ≥ 0`, every rational solution is `b(x/q) u(x)/c(x)` with a polynomial
//! `u` in `x` and `1/x`, whose lowest and highest powers are bounded by the
//! outer coefficients.
//!
//! T. H. Koornwinder, On Zeilberger's algorithm and its q-analogue, J.
//! Comput. Appl. Math. 48 (1993), 91-111; P. Paule, A. Riese, A Mathematica
//! q-analogue of Zeilberger's algorithm, Fields Inst. Commun. 14 (1997),
//! 179-210.

use verin_kernel::Error;

use super::Base;
use crate::field::{ConstantField, Field, Fraction, is_work_limit};
use crate::linear_algebra;
use crate::polynomial::{self, Polynomial};
use crate::reading::Constant;

/// The widest range of powers, and the longest distance of two factors.
const DEGREE: i64 = 300;

#[derive(Clone, Debug)]
pub struct Solutions {
    /// A basis of all `(y, c)`.
    pub basis: Vec<(Fraction<Constant>, Vec<Constant>)>,
    /// A solution could have a power above the limit.
    pub truncated: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Telescoper {
    /// `y`.
    Found(Fraction<Constant>),
    /// There is no q-hypergeometric `G`, for `q` an indeterminate; `k`, with
    /// the difference 1, is not q-hypergeometric. `exhaustive`
    /// is not set for symbols other than `q`, where special values can have one,
    /// and not where a limit stopped the search.
    Absent { exhaustive: bool },
}

struct NormalForm {
    a: Polynomial<Constant>,
    b: Polynomial<Constant>,
    c: Polynomial<Constant>,
}

/// The form of a nonzero quotient, or `None` above the limit.
fn normal_form(
    base: &Base<'_, '_, '_, '_>,
    ratio: &Fraction<Constant>,
) -> Result<Option<NormalForm>, Error> {
    let k = base.functions.constants;
    let (mut a, mut b) = (ratio.numerator.clone(), ratio.denominator.clone());
    let mut distances = Vec::new();
    let right = k.factor(&b)?;
    for (p, _) in k.factor(&a)? {
        for (s, _) in &right {
            if let Some(h) = base.distance(&p, s)?
                && h > 0
                && !distances.contains(&h)
            {
                distances.push(h);
            }
        }
    }
    distances.sort_unstable();
    let mut c = Polynomial::constant(k, k.one());
    for h in distances {
        k.check()?;
        let common = polynomial::gcd(k, &a, &base.dilate(&b, h)?)?;
        let degree = common.degree_or_zero() as i64;
        if degree == 0 {
            continue;
        }
        if h.saturating_mul(degree) > DEGREE {
            return Ok(None);
        }
        // g(x)/g(x/qʰ) = s(q x)/s(x) for s = g(x/q) ⋯ g(x/qʰ).
        a = polynomial::divide_with_remainder(k, &a, &common)?.0;
        b = polynomial::divide_with_remainder(k, &b, &base.dilate(&common, -h)?)?.0;
        for i in 1..=h {
            c = polynomial::multiply(k, &c, &base.dilate(&common, -i)?)?;
        }
    }
    Ok(Some(NormalForm { a, b, c }))
}

/// The lowest power with a coefficient that is not zero.
fn lowest(k: &impl Field<Element = Constant>, p: &Polynomial<Constant>) -> Option<i64> {
    p.coefficients()
        .iter()
        .position(|c| !k.is_zero(c))
        .map(|power| power as i64)
}

/// All solutions, for a nonzero `ρ`.
pub fn telescopers(
    base: &Base<'_, '_, '_, '_>,
    ratio: &Fraction<Constant>,
    right: &[Fraction<Constant>],
) -> Result<Solutions, Error> {
    let f = base.functions;
    let k = f.constants;
    if f.is_zero(ratio) {
        return Err(crate::internal("a term with the quotient zero"));
    }
    // y = z/D and gⱼ = pⱼ/D: the quotient becomes ρ D(x)/D(q x).
    let (numerators, common) = crate::recurrence::clear_denominators(f, right)?;
    let inner = f.multiply(ratio, &f.fraction(&common, &base.dilate(&common, 1)?)?)?;
    let truncated = Solutions {
        basis: Vec::new(),
        truncated: true,
    };
    let Some(NormalForm { a, b, c }) = normal_form(base, &inner)? else {
        return Ok(truncated);
    };
    // a(x) u(q x) - b(x/q) u(x) = c(x) Σ cⱼ pⱼ(x)
    let b = base.dilate(&b, -1)?;
    let mut sides = Vec::with_capacity(numerators.len());
    for p in &numerators {
        sides.push(polynomial::multiply(k, p, &c)?);
    }
    let (Some(a_low), Some(b_low), Some(a_high), Some(b_high)) = (
        lowest(k, &a),
        lowest(k, &b),
        a.degree().map(|degree| degree as i64),
        b.degree().map(|degree| degree as i64),
    ) else {
        return Err(crate::internal("a normal form with a zero part"));
    };
    // The outer powers of u come from the right side, or cancel on the left
    // where qᵉ is the quotient of two outer coefficients.
    let balance = |left: i64, right: i64| -> Result<Option<i64>, Error> {
        if left != right {
            return Ok(None);
        }
        let at = left as usize;
        let quotient = k.divide(&b.coefficient(k, at), &a.coefficient(k, at))?;
        Ok(base.exponent(&quotient))
    };
    let low = sides
        .iter()
        .filter_map(|side| lowest(k, side))
        .min()
        .map(|power| power - a_low.min(b_low))
        .into_iter()
        .chain(balance(a_low, b_low)?)
        .min();
    let high = sides
        .iter()
        .filter_map(|side| side.degree().map(|degree| degree as i64))
        .max()
        .map(|power| power - a_high.max(b_high))
        .into_iter()
        .chain(balance(a_high, b_high)?)
        .max();
    let (low, unknowns) = match (low, high) {
        (Some(low), Some(high)) if low <= high => {
            if high - low > DEGREE || low.abs() > DEGREE {
                return Ok(truncated);
            }
            (low, (high - low + 1) as usize)
        }
        _ => (0, 0),
    };

    // Columns: the images of x^(low+i), and the right sides, all times
    // x^(-low) if low is negative.
    let raise = |p: &Polynomial<Constant>, by: i64| {
        let mut all = vec![k.zero(); by as usize];
        all.extend(p.coefficients().iter().cloned());
        Polynomial::new(k, all)
    };
    let mut columns = Vec::with_capacity(unknowns + sides.len());
    for i in 0..unknowns as i64 {
        k.check()?;
        let scale = base.power(low + i)?;
        let image = polynomial::subtract(k, &polynomial::scale(k, &a, &scale)?, &b)?;
        columns.push(raise(&image, i + low.max(0)));
    }
    for side in &sides {
        columns.push(raise(&polynomial::negate(k, side)?, (-low).max(0)));
    }
    let height = columns
        .iter()
        .map(|column| column.coefficients().len())
        .max()
        .unwrap_or(0);
    let rows = (0..height)
        .map(|power| {
            columns
                .iter()
                .map(|column| column.coefficient(k, power))
                .collect()
        })
        .collect();
    let below = polynomial::multiply(k, &c, &common)?;
    let x = f.variable();
    let mut basis = Vec::new();
    for vector in linear_algebra::null_space(k, rows, columns.len())? {
        let (own, constants) = vector.split_at(unknowns);
        let u = Polynomial::new(k, own.to_vec());
        let y = f.fraction(&polynomial::multiply(k, &b, &u)?, &below)?;
        let y = if f.is_zero(&y) {
            y
        } else {
            f.multiply(&y, &f.power(&x, low)?)?
        };
        if !telescopes(base, ratio, right, &y, constants)? {
            return Err(crate::internal("a q-telescoper fails its check"));
        }
        basis.push((y, constants.to_vec()));
    }
    Ok(Solutions {
        basis,
        truncated: false,
    })
}

/// The check: `ρ(x) y(q x) - y(x) = Σ cⱼ gⱼ(x)`, expanded.
pub fn telescopes(
    base: &Base<'_, '_, '_, '_>,
    ratio: &Fraction<Constant>,
    right: &[Fraction<Constant>],
    y: &Fraction<Constant>,
    constants: &[Constant],
) -> Result<bool, Error> {
    let f = base.functions;
    let mut rest = f.subtract(&f.multiply(ratio, &base.dilate_fraction(y, 1)?)?, y)?;
    for (g, c) in right.iter().zip(constants) {
        rest = f.subtract(&rest, &f.scale(g, c)?)?;
    }
    Ok(right.len() == constants.len() && f.is_zero(&rest))
}

/// q-Gosper: `y` with `g t(k) = Δ(y t(k))`.
pub fn telescoper(
    base: &Base<'_, '_, '_, '_>,
    ratio: &Fraction<Constant>,
    g: &Fraction<Constant>,
) -> Result<Telescoper, Error> {
    let f = base.functions;
    let k = f.constants;
    let found = match telescopers(base, ratio, std::slice::from_ref(g)) {
        Err(error) if is_work_limit(&error) => {
            return Ok(Telescoper::Absent { exhaustive: false });
        }
        other => other?,
    };
    for (y, c) in &found.basis {
        if !k.is_zero(&c[0]) {
            return Ok(Telescoper::Found(f.scale(y, &k.inverse(&c[0])?)?));
        }
    }
    Ok(Telescoper::Absent {
        exhaustive: !found.truncated && k.count == 1,
    })
}
