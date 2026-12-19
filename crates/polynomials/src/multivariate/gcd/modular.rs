//! Brown's dense modular gcd over Z/p (Brown 1971; Geddes, Czapor, and
//! Labahn, Algorithms for Computer Algebra, algorithm 7.2), interpolating
//! the gcd and both cofactors together.
//!
//! In variables `x_0..x_v` the polynomials are read in `Z/p[x_v][x_0..]`:
//! contents in `x_v` are removed, `gamma` is the gcd of the leading
//! coefficients, and images at `x_v = alpha` (computed recursively) are
//! scaled to leading coefficient `gamma(alpha)`. Images whose leading
//! monomial is larger than the smallest seen are unlucky and dropped.
//! After the first image, later ones are found by sparse interpolation
//! on its monomials when that works (see `sparse`), and the
//! interpolated gcd is tried by trial division as soon as a point leaves
//! it unchanged. Otherwise interpolation stops by Brown's degree test: once
//! `n > deg H + deg A` (and likewise for `B`, `gamma a`, and `gamma b`),
//! `H * A = gamma * a` holds identically because it holds at `n` points,
//! so `H` is a common divisor; its leading monomial then makes it the gcd.

use std::cmp::Ordering;

use verin_execution::{Interrupt, Run, map_in_order};
use verin_number_theory::Modulus;

use super::sparse::sparse_image;
use crate::multivariate::modular::{ModularMultivariate, compare_lexicographic};
use crate::{ModularPolynomial, PolynomialError};

/// Evaluation points tried per level before giving the prime up.
const MAXIMUM_POINTS: u64 = 1 << 16;

/// Images the degree test would still need before trial division is
/// worth trying.
const TRIAL_SAVING: usize = 4;

/// Grain is independent of the thread count. Neither a prime task nor a
/// point task starts another map: only one axis of Brown runs in parallel.
pub(super) const IMAGE_BATCH: usize = 4;
// The degree-five height-sweep case is too small to amortize dispatch.
const POINT_BATCH_WORK: usize = 1 << 15;

type Image = (
    ModularMultivariate,
    ModularMultivariate,
    ModularMultivariate,
);

/// A polynomial in `x_0..x_v` as coefficients in `Z/p[x_v]`, keyed by the
/// exponent vector with `x_v` zeroed, in decreasing order.
type Recursive = Vec<(Vec<u32>, ModularPolynomial)>;

/// The gcd and cofactors from the evaluations so far.
struct Interpolation {
    lead: Vec<u32>,
    points: usize,
    /// `prod (x_v - alpha)` over the points used.
    vanishing: ModularPolynomial,
    gcd: Recursive,
    left: Recursive,
    right: Recursive,
}

/// The `index`-th evaluation point: distinct for `index < p`.
pub(crate) fn evaluation_point(modulus: Modulus, index: u64) -> u64 {
    let step = modulus.reduce(0x9E37_79B9_7F4A_7C15);
    let step = if step == 0 { 1 } else { step };
    modulus.add(
        1 % modulus.value(),
        modulus.multiply(index % modulus.value(), step),
    )
}

/// `(g, a / g, b / g)` for nonzero `a`, `b` in the first `level`
/// variables (the rest absent), `g` with leading coefficient 1. `None`
/// when no usable evaluation point was found.
pub(crate) fn modular_gcd(
    a: &ModularMultivariate,
    b: &ModularMultivariate,
    level: usize,
    run: &Run,
) -> Result<Option<Image>, PolynomialError> {
    modular_image(a, b, level, true, run)
}

pub(super) fn modular_image(
    a: &ModularMultivariate,
    b: &ModularMultivariate,
    level: usize,
    batch_points: bool,
    run: &Run,
) -> Result<Option<Image>, PolynomialError> {
    run.check()?;
    let count = a.variable_count;
    if level <= 1 {
        let (gcd, left, right) = a.to_univariate(0).gcd(&b.to_univariate(0), run)?;
        return Ok(Some((
            ModularMultivariate::from_univariate(&gcd, count, 0),
            ModularMultivariate::from_univariate(&left, count, 0),
            ModularMultivariate::from_univariate(&right, count, 0),
        )));
    }
    let variable = level - 1;
    let modulus = a.modulus;
    let left = to_recursive(a, variable);
    let right = to_recursive(b, variable);
    let left_content = content(&left, run)?;
    let right_content = content(&right, run)?;
    let common_content = left_content.gcd_only(&right_content, run)?;
    let left = divide_coefficients(left, &left_content, run)?;
    let right = divide_coefficients(right, &right_content, run)?;
    let left_lead = &left[0].1;
    let right_lead = &right[0].1;
    let gamma = left_lead.gcd_only(right_lead, run)?;
    let gamma_degree = gamma.degree().unwrap_or(0);
    let left_bound = gamma_degree + degree(&left);
    let right_bound = gamma_degree + degree(&right);
    let mut state: Option<Interpolation> = None;
    let minimum_points = left_bound.max(right_bound) + 1;
    let limit = MAXIMUM_POINTS.min(modulus.value());
    let parallel = batch_points
        && minimum_points >= IMAGE_BATCH
        && point_work(&left, &right, variable).saturating_mul(IMAGE_BATCH) >= POINT_BATCH_WORK;
    let point = |index, form: Option<&ModularMultivariate>| -> Result<_, PolynomialError> {
        let alpha = evaluation_point(modulus, index);
        if left_lead.evaluate(alpha) == 0 || right_lead.evaluate(alpha) == 0 {
            return Ok((alpha, None));
        }
        let left = evaluate(&left, alpha, modulus, count);
        let right = evaluate(&right, alpha, modulus, count);
        if let Some(form) = form
            && let Some(image) = sparse_image(&left, &right, form, level - 1, run)?
        {
            return Ok((alpha, Some(Some(image))));
        }
        let image = modular_image(&left, &right, level - 1, false, run)?;
        Ok((alpha, Some(image)))
    };
    // The first image's gcd: later images assume its monomials.
    let mut form: Option<ModularMultivariate> = None;
    let mut pending = Vec::new().into_iter();
    let mut index = 0;
    let mut next_trial = 0;
    loop {
        run.check()?;
        let points = state.as_ref().map_or(0, |state| state.points);
        let sample = if let Some(sample) = pending.next() {
            sample
        } else if index == limit {
            return Ok(None);
        } else if parallel
            // The first image alone: the rest take its monomials.
            && form.is_some()
            && minimum_points.saturating_sub(points) >= IMAGE_BATCH
            && limit - index >= IMAGE_BATCH as u64
        {
            let indices = std::array::from_fn::<_, IMAGE_BATCH, _>(|i| index + i as u64);
            // The parent consumes results in point order, including unusable
            // images and errors. A later failed image must not win the race.
            let shape = form.as_ref();
            let batch = map_in_order(run, &indices, |_, &index| {
                Ok::<_, Interrupt>(point(index, shape))
            })?;
            index += IMAGE_BATCH as u64;
            pending = batch.into_iter();
            pending.next().expect("nonempty point batch")
        } else {
            let sample = point(index, form.as_ref());
            index += 1;
            sample
        };
        let (alpha, image) = sample?;
        let Some(image) = image else {
            continue;
        };
        let Some((gcd, left_cofactor, right_cofactor)) = image else {
            return Ok(None);
        };
        let lead = gcd.terms[0].0.clone();
        // Sparse images need three variables below this one.
        if level > 3
            && form
                .as_ref()
                .is_none_or(|form| compare_lexicographic(&lead, &form.terms[0].0) == Ordering::Less)
        {
            form = Some(gcd.clone());
        }
        let gcd = gcd.scale(gamma.evaluate(alpha));
        state = Some(match state {
            Some(current) => match compare_lexicographic(&lead, &current.lead) {
                Ordering::Greater => current,
                Ordering::Less => start(lead, alpha, &gcd, &left_cofactor, &right_cofactor),
                Ordering::Equal => {
                    extend(current, alpha, &gcd, &left_cofactor, &right_cofactor, run)?
                }
            },
            None => start(lead, alpha, &gcd, &left_cofactor, &right_cofactor),
        });
        let current = state.as_ref().expect("just set");
        let gcd_degree = degree(&current.gcd);
        // The last point changed nothing: try `H` by trial division, when
        // that can save a few images.
        if current.points >= gcd_degree + 2
            && current.points >= next_trial
            && current.points + TRIAL_SAVING <= left_bound.max(right_bound)
        {
            if let Some(found) = divided(
                &current.gcd,
                &left,
                &right,
                [&left_content, &right_content, &common_content],
                variable,
                count,
                run,
            )? {
                return Ok(Some(found));
            }
            next_trial = current.points * 2;
        }
        if current.points > gcd_degree + degree(&current.left)
            && current.points > gcd_degree + degree(&current.right)
            && current.points > left_bound
            && current.points > right_bound
        {
            break;
        }
    }
    let current = state.expect("set before leaving the loop");
    finish(
        current,
        &[left_content, right_content, common_content, gamma],
        variable,
        count,
        run,
    )
}

/// Work of an image: Horner terms times the interpolation grid in the
/// remaining variables. Saturate on large degrees; this only selects grain.
fn point_work(left: &Recursive, right: &Recursive, variables: usize) -> usize {
    let terms = left.iter().chain(right);
    let coefficients = terms
        .clone()
        .fold(0usize, |n, (_, p)| n.saturating_add(p.coefficients().len()));
    (0..variables).fold(coefficients, |work, i| {
        let degree = terms
            .clone()
            .map(|(powers, _)| powers[i] as usize)
            .max()
            .unwrap_or(0);
        work.saturating_mul(degree.saturating_add(1))
    })
}

/// From the interpolated `H`, `A`, `B` with `H * A = gamma * a'`: the gcd
/// `c * pp(H)` and cofactors, normalized to leading coefficient 1.
fn finish(
    current: Interpolation,
    contents: &[ModularPolynomial; 4],
    variable: usize,
    count: usize,
    run: &Run,
) -> Result<
    Option<(
        ModularMultivariate,
        ModularMultivariate,
        ModularMultivariate,
    )>,
    PolynomialError,
> {
    let [left_content, right_content, common_content, gamma] = contents;
    let gcd_content = content(&current.gcd, run)?;
    let primitive = divide_coefficients(current.gcd, &gcd_content, run)?;
    // a' / pp(H) = cont(H) * A / gamma.
    let left_part = match scale_and_divide(current.left, &gcd_content, gamma, run) {
        Ok(value) => value,
        Err(PolynomialError::NotDivisible) => return Ok(None),
        Err(other) => return Err(other),
    };
    let right_part = match scale_and_divide(current.right, &gcd_content, gamma, run) {
        Ok(value) => value,
        Err(PolynomialError::NotDivisible) => return Ok(None),
        Err(other) => return Err(other),
    };
    let left_scale = left_content.divide_exact(common_content, run)?;
    let right_scale = right_content.divide_exact(common_content, run)?;
    let gcd = multiply_coefficients(primitive, common_content, run)?;
    let left = multiply_coefficients(left_part, &left_scale, run)?;
    let right = multiply_coefficients(right_part, &right_scale, run)?;
    let gcd = from_recursive(&gcd, variable, count, common_content.modulus());
    let left = from_recursive(&left, variable, count, common_content.modulus());
    let right = from_recursive(&right, variable, count, common_content.modulus());
    let lead = gcd.leading_coefficient();
    let Some(inverse) = gcd.modulus.inverse(lead) else {
        return Err(PolynomialError::NotInvertible);
    };
    Ok(Some((
        gcd.scale(inverse),
        left.scale(lead),
        right.scale(lead),
    )))
}

/// The gcd and cofactors when the interpolated `H` is already right:
/// `pp(H)` divides `a'` and `b'` (the inputs without their contents in
/// `x_v`). It then divides `g' = gcd(a', b')`, and its leading monomial in
/// the other variables is that of the images, which is at least that of
/// `g'` (`lc g'` divides `gamma`, nonzero at every point used); so `g'` is
/// `pp(H)` times a polynomial in `x_v` alone, a constant as `g'` is
/// primitive. Interpolation needs only `deg H + 2` points instead of
/// enough for the cofactors, far fewer when the gcd is small.
fn divided(
    gcd: &Recursive,
    left: &Recursive,
    right: &Recursive,
    contents: [&ModularPolynomial; 3],
    variable: usize,
    count: usize,
    run: &Run,
) -> Result<Option<Image>, PolynomialError> {
    let [left_content, right_content, common_content] = contents;
    let modulus = common_content.modulus();
    let gcd_content = content(gcd, run)?;
    let primitive = divide_coefficients(gcd.clone(), &gcd_content, run)?;
    let divisor = from_recursive(&primitive, variable, count, modulus);
    let a = from_recursive(left, variable, count, modulus);
    let Some(left_part) = a.divide_exact(&divisor, run)? else {
        return Ok(None);
    };
    let b = from_recursive(right, variable, count, modulus);
    let Some(right_part) = b.divide_exact(&divisor, run)? else {
        return Ok(None);
    };
    let left_scale = left_content.divide_exact(common_content, run)?;
    let right_scale = right_content.divide_exact(common_content, run)?;
    let gcd = multiply_coefficients(primitive, common_content, run)?;
    let left = multiply_coefficients(to_recursive(&left_part, variable), &left_scale, run)?;
    let right = multiply_coefficients(to_recursive(&right_part, variable), &right_scale, run)?;
    let gcd = from_recursive(&gcd, variable, count, modulus);
    let left = from_recursive(&left, variable, count, modulus);
    let right = from_recursive(&right, variable, count, modulus);
    let lead = gcd.leading_coefficient();
    let Some(inverse) = modulus.inverse(lead) else {
        return Err(PolynomialError::NotInvertible);
    };
    Ok(Some((
        gcd.scale(inverse),
        left.scale(lead),
        right.scale(lead),
    )))
}

fn start(
    lead: Vec<u32>,
    alpha: u64,
    gcd: &ModularMultivariate,
    left: &ModularMultivariate,
    right: &ModularMultivariate,
) -> Interpolation {
    let modulus = gcd.modulus;
    Interpolation {
        lead,
        points: 1,
        vanishing: ModularPolynomial::new(modulus, vec![modulus.negate(alpha), 1]),
        gcd: constants(gcd),
        left: constants(left),
        right: constants(right),
    }
}

fn extend(
    current: Interpolation,
    alpha: u64,
    gcd: &ModularMultivariate,
    left: &ModularMultivariate,
    right: &ModularMultivariate,
    run: &Run,
) -> Result<Interpolation, PolynomialError> {
    let modulus = gcd.modulus;
    let Some(inverse) = modulus.inverse(current.vanishing.evaluate(alpha)) else {
        return Err(PolynomialError::NotInvertible);
    };
    let factor = ModularPolynomial::new(modulus, vec![modulus.negate(alpha), 1]);
    Ok(Interpolation {
        gcd: newton(&current.gcd, gcd, alpha, &current.vanishing, inverse, run)?,
        left: newton(&current.left, left, alpha, &current.vanishing, inverse, run)?,
        right: newton(
            &current.right,
            right,
            alpha,
            &current.vanishing,
            inverse,
            run,
        )?,
        vanishing: current.vanishing.multiply(&factor, run)?,
        points: current.points + 1,
        lead: current.lead,
    })
}

/// One Newton step: the interpolant through the old points and
/// `image` at `alpha`.
fn newton(
    old: &Recursive,
    image: &ModularMultivariate,
    alpha: u64,
    vanishing: &ModularPolynomial,
    inverse: u64,
    run: &Run,
) -> Result<Recursive, PolynomialError> {
    let modulus = vanishing.modulus();
    let zero = ModularPolynomial::zero(modulus);
    let mut result = Vec::with_capacity(old.len().max(image.terms.len()));
    let mut i = 0;
    let mut j = 0;
    while i < old.len() || j < image.terms.len() {
        run.check()?;
        let comparison = if i == old.len() {
            Ordering::Less
        } else if j == image.terms.len() {
            Ordering::Greater
        } else {
            compare_lexicographic(&old[i].0, &image.terms[j].0)
        };
        let (key, previous, value) = match comparison {
            Ordering::Greater => {
                i += 1;
                (&old[i - 1].0, &old[i - 1].1, 0)
            }
            Ordering::Less => {
                j += 1;
                (&image.terms[j - 1].0, &zero, image.terms[j - 1].1)
            }
            Ordering::Equal => {
                i += 1;
                j += 1;
                (&old[i - 1].0, &old[i - 1].1, image.terms[j - 1].1)
            }
        };
        let delta = modulus.multiply(modulus.subtract(value, previous.evaluate(alpha)), inverse);
        let next = if delta == 0 {
            previous.clone()
        } else {
            // Fuse scale and add: the growing vanishing polynomial is
            // shared, and each interpolant needs just one new buffer.
            // The previous degree is lower than the degree of the monic
            // vanishing polynomial, so its top coefficient is delta.
            debug_assert!(previous.coefficients().len() < vanishing.coefficients().len());
            let coefficients = vanishing
                .coefficients()
                .iter()
                .enumerate()
                .map(|(i, &c)| {
                    modulus.add(
                        previous.coefficients().get(i).copied().unwrap_or(0),
                        modulus.multiply(c, delta),
                    )
                })
                .collect();
            ModularPolynomial::from_normalized(modulus, coefficients)
        };
        if !next.is_zero() {
            result.push((key.clone(), next));
        }
    }
    Ok(result)
}

fn constants(polynomial: &ModularMultivariate) -> Recursive {
    let mut result = Vec::with_capacity(polynomial.terms.len());
    for (exponents, value) in &polynomial.terms {
        result.push((
            exponents.clone(),
            ModularPolynomial::constant(polynomial.modulus, *value),
        ));
    }
    result
}

/// Groups the terms by their exponents other than `x_variable` (the
/// variables after it are absent, so groups are contiguous).
fn to_recursive(polynomial: &ModularMultivariate, variable: usize) -> Recursive {
    let modulus = polynomial.modulus;
    let mut result: Recursive = Vec::new();
    let mut index = 0;
    while index < polynomial.terms.len() {
        let mut key = polynomial.terms[index].0.clone();
        let top = key[variable] as usize;
        key[variable] = 0;
        let mut coefficients = vec![0u64; top + 1];
        while index < polynomial.terms.len()
            && same_prefix(&polynomial.terms[index].0, &key, variable)
        {
            let power = polynomial.terms[index].0[variable] as usize;
            coefficients[power] = polynomial.terms[index].1;
            index += 1;
        }
        result.push((key, ModularPolynomial::new(modulus, coefficients)));
    }
    result
}

fn same_prefix(exponents: &[u32], key: &[u32], variable: usize) -> bool {
    let mut index = 0;
    while index < variable {
        if exponents[index] != key[index] {
            return false;
        }
        index += 1;
    }
    true
}

fn from_recursive(
    polynomial: &Recursive,
    variable: usize,
    count: usize,
    modulus: Modulus,
) -> ModularMultivariate {
    let mut terms = Vec::new();
    for (key, coefficient) in polynomial {
        let mut power = coefficient.coefficients().len();
        while power > 0 {
            power -= 1;
            let value = coefficient.coefficients()[power];
            if value != 0 {
                let mut exponents = key.clone();
                exponents[variable] = power as u32;
                terms.push((exponents, value));
            }
        }
    }
    ModularMultivariate {
        modulus,
        variable_count: count,
        terms,
    }
}

fn evaluate(
    polynomial: &Recursive,
    alpha: u64,
    modulus: Modulus,
    count: usize,
) -> ModularMultivariate {
    let mut terms = Vec::with_capacity(polynomial.len());
    for (key, coefficient) in polynomial {
        let value = coefficient.evaluate(alpha);
        if value != 0 {
            terms.push((key.clone(), value));
        }
    }
    ModularMultivariate {
        modulus,
        variable_count: count,
        terms,
    }
}

/// The monic gcd of the coefficients.
fn content(polynomial: &Recursive, run: &Run) -> Result<ModularPolynomial, PolynomialError> {
    let mut result = polynomial[0].1.make_monic()?;
    let mut index = 1;
    while index < polynomial.len() && result.degree() != Some(0) {
        result = result.gcd_only(&polynomial[index].1, run)?;
        index += 1;
    }
    Ok(result)
}

fn degree(polynomial: &[(Vec<u32>, ModularPolynomial)]) -> usize {
    let mut result = 0;
    for (_, coefficient) in polynomial {
        result = result.max(coefficient.degree().unwrap_or(0));
    }
    result
}

fn divide_coefficients(
    mut polynomial: Recursive,
    divisor: &ModularPolynomial,
    run: &Run,
) -> Result<Recursive, PolynomialError> {
    if divisor.degree() == Some(0) && divisor.leading_coefficient() == 1 {
        return Ok(polynomial);
    }
    for (_, coefficient) in &mut polynomial {
        *coefficient = coefficient.divide_exact(divisor, run)?;
    }
    Ok(polynomial)
}

fn multiply_coefficients(
    mut polynomial: Recursive,
    factor: &ModularPolynomial,
    run: &Run,
) -> Result<Recursive, PolynomialError> {
    if factor.degree() == Some(0) && factor.leading_coefficient() == 1 {
        return Ok(polynomial);
    }
    for (_, coefficient) in &mut polynomial {
        *coefficient = coefficient.multiply(factor, run)?;
    }
    Ok(polynomial)
}

fn scale_and_divide(
    polynomial: Recursive,
    factor: &ModularPolynomial,
    divisor: &ModularPolynomial,
    run: &Run,
) -> Result<Recursive, PolynomialError> {
    let scaled = multiply_coefficients(polynomial, factor, run)?;
    divide_coefficients(scaled, divisor, run)
}
