//! Where the solution of an initial-value problem exists and is the only
//! one.

use std::collections::BTreeMap;

use verin_kernel::{Ctx, Error, Rational};
use verin_polynomials::RationalPolynomial;

use super::{End, RationalFunction, neighbors};

/// An open interval around the initial point.
#[derive(Clone, Debug, PartialEq)]
pub struct LinearInterval {
    pub lower: End,
    pub upper: End,
}

/// For `Σ cᵢ y⁽ⁱ⁾ = g` with any values of `y, …, y⁽ⁿ⁻¹⁾` at `at`: an open
/// interval on which the solution exists and is the only one. `None` when
/// `at` is a zero of the leading coefficient or a pole.
///
/// The zeros of the polynomials `excluded` stay outside: the equation may be
/// undefined where its coefficients, in lowest terms, no longer show it.
///
/// It reaches to the next real pole of a coefficient or of `g`, or zero of
/// the leading coefficient. There `y⁽ⁿ⁾` is a linear function of the others
/// with continuous coefficients, which are bounded on each closed part, so
/// that Picard's iteration converges on all of it. (E. A. Coddington and
/// N. Levinson, Theory of Ordinary Differential Equations, 1955, chapter 3,
/// theorem 1.1.) A solution can exist beyond the interval.
pub fn linear_interval(
    ctx: &Ctx<'_>,
    coefficients: &[RationalFunction],
    right: &RationalFunction,
    excluded: &[RationalPolynomial],
    at: &Rational,
) -> Result<Option<LinearInterval>, Error> {
    let run = ctx.run();
    let Some(lead) = coefficients.last().filter(|lead| !lead.is_zero()) else {
        return Err(crate::internal("the leading coefficient is zero"));
    };
    let mut singular = lead.numerator.clone();
    for c in coefficients.iter().chain([right]) {
        singular = singular.multiply(&c.denominator, run)?;
    }
    for p in excluded.iter().filter(|p| !p.is_zero()) {
        singular = singular.multiply(p, run)?;
    }
    Ok(neighbors(ctx, &singular, at)?.map(|[lower, upper]| LinearInterval { lower, upper }))
}

/// A polynomial in `u = x - x₀` and `v = y - y₀`: the coefficient of
/// `uⁱ vʲ` at `(i, j)`.
pub type Plane = BTreeMap<(u32, u32), Rational>;

/// `y' = above(u, v)/below(u, v)`, where none of `nonzero` vanishes.
///
/// The equation `y y' = y` says `y' = 1` only for `y ≠ 0`: a solution that
/// reaches zero can stay there. So the factor of `y'` is one of them.
#[derive(Clone, Debug, PartialEq)]
pub struct Slope {
    pub above: Plane,
    pub below: Plane,
    pub nonzero: Vec<Plane>,
}

/// On `|u| ≤ width`, `|v| ≤ height` the slope is defined, with an absolute
/// value of at most `bound`, and none of its `nonzero` polynomials vanishes.
///
/// By the theorem of Picard and Lindelöf there is exactly one solution on
/// `|x - x₀| ≤ half_width = min(width, height/bound)`, and it stays in the
/// rectangle: a rational function has bounded derivatives where its
/// denominator is bounded away from zero, and no solution can leave the
/// rectangle sooner. In Lean: `IsPicardLindelof` with the Lipschitz constant
/// of a continuous derivative on a convex compact set, and
/// `ODE_solution_unique`.
#[derive(Clone, Debug, PartialEq)]
pub struct Rectangle {
    pub width: Rational,
    pub height: Rational,
    pub bound: Rational,
    pub half_width: Rational,
}

/// The sizes `2ⁿ` tried for the sides are those with `|n|` up to this.
const SIZES: i64 = 12;

/// The rectangle with the longest interval among those tried; `None` when
/// the slope is not defined at the point, or no rectangle was found.
pub fn rectangle(ctx: &Ctx<'_>, slope: &Slope) -> Result<Option<Rectangle>, Error> {
    let run = ctx.run();
    let two = Rational::from_i128_ratio(2, 1)?;
    let mut best: Option<Rectangle> = None;
    for wide in -SIZES..=SIZES {
        ctx.check()?;
        let width = two.power(wide, run)?;
        if best.as_ref().is_some_and(|best| best.half_width >= width) {
            continue;
        }
        for high in -SIZES..=SIZES {
            let height = two.power(high, run)?;
            let Some(bound) = slope_bound(ctx, slope, &width, &height)? else {
                // A larger rectangle has no smaller denominator.
                break;
            };
            let half_width = if bound.is_zero() {
                width.clone()
            } else {
                height.divide(&bound, run)?.min(width.clone())
            };
            if best
                .as_ref()
                .is_none_or(|best| best.half_width < half_width)
            {
                best = Some(Rectangle {
                    width: width.clone(),
                    height,
                    bound,
                    half_width,
                });
            }
        }
    }
    Ok(best)
}

/// Whether the numbers of a rectangle are right: the check of its claim,
/// by the triangle inequality alone.
pub fn verify_rectangle(
    ctx: &Ctx<'_>,
    slope: &Slope,
    rectangle: &Rectangle,
) -> Result<bool, Error> {
    if rectangle.width.signum() <= 0
        || rectangle.height.signum() <= 0
        || rectangle.half_width.signum() <= 0
        || rectangle.half_width > rectangle.width
    {
        return Ok(false);
    }
    let Some(bound) = slope_bound(ctx, slope, &rectangle.width, &rectangle.height)? else {
        return Ok(false);
    };
    let reached = rectangle.half_width.multiply(&rectangle.bound, ctx.run())?;
    Ok(bound <= rectangle.bound && reached <= rectangle.height)
}

/// `Σ |aᵢⱼ| wⁱ hʲ / (|b₀₀| - Σ |bᵢⱼ| wⁱ hʲ)`, or `None` when this denominator
/// or the same number for one of `nonzero` is not positive.
fn slope_bound(
    ctx: &Ctx<'_>,
    slope: &Slope,
    width: &Rational,
    height: &Rational,
) -> Result<Option<Rational>, Error> {
    let run = ctx.run();
    let size = |p: &Plane, with_constant: bool| -> Result<Rational, Error> {
        let mut sum = Rational::ZERO;
        for ((i, j), c) in p {
            if !with_constant && (*i, *j) == (0, 0) {
                continue;
            }
            let term = width
                .power(i64::from(*i), run)?
                .multiply(&height.power(i64::from(*j), run)?, run)?
                .multiply(&c.abs(), run)?;
            sum = sum.add(&term, run)?;
        }
        Ok(sum)
    };
    let gap = |p: &Plane| -> Result<Rational, Error> {
        let constant = p.get(&(0, 0)).map_or(Rational::ZERO, Rational::abs);
        Ok(constant.subtract(&size(p, false)?, run)?)
    };
    for p in &slope.nonzero {
        if gap(p)?.signum() <= 0 {
            return Ok(None);
        }
    }
    let below = gap(&slope.below)?;
    if below.signum() <= 0 {
        return Ok(None);
    }
    Ok(Some(size(&slope.above, true)?.divide(&below, run)?))
}

/// `p(x₀ + u, y₀ + v)` for `p` given by its coefficients of `xⁱ yʲ`.
pub fn moved(ctx: &Ctx<'_>, p: &Plane, x: &Rational, y: &Rational) -> Result<Plane, Error> {
    let run = ctx.run();
    let mut sum = Plane::new();
    for ((i, j), c) in p {
        ctx.check()?;
        let in_u = binomial_row(ctx, *i, x)?;
        let in_v = binomial_row(ctx, *j, y)?;
        for (a, first) in in_u.iter().enumerate() {
            for (b, second) in in_v.iter().enumerate() {
                let term = c.multiply(first, run)?.multiply(second, run)?;
                if term.is_zero() {
                    continue;
                }
                let slot = sum.entry((a as u32, b as u32)).or_insert(Rational::ZERO);
                *slot = slot.add(&term, run)?;
            }
        }
    }
    sum.retain(|_, c| !c.is_zero());
    Ok(sum)
}

/// The coefficients of `(at + u)ⁿ`.
fn binomial_row(ctx: &Ctx<'_>, n: u32, at: &Rational) -> Result<Vec<Rational>, Error> {
    let run = ctx.run();
    let mut row = vec![Rational::ONE];
    for _ in 0..n {
        let mut next = vec![Rational::ZERO; row.len() + 1];
        for (index, c) in row.iter().enumerate() {
            next[index] = next[index].add(&c.multiply(at, run)?, run)?;
            next[index + 1] = next[index + 1].add(c, run)?;
        }
        row = next;
    }
    Ok(row)
}

/// The coefficient polynomial of `y⁰` of a plane polynomial that is free of
/// `x`, as one in `y`; `None` when `x` occurs.
pub fn in_y_alone(p: &Plane) -> Option<RationalPolynomial> {
    let mut coefficients: Vec<Rational> = Vec::new();
    for ((i, j), c) in p {
        if *i > 0 {
            return None;
        }
        let index = *j as usize;
        if coefficients.len() <= index {
            coefficients.resize(index + 1, Rational::ZERO);
        }
        coefficients[index] = c.clone();
    }
    Some(RationalPolynomial::new(coefficients))
}
