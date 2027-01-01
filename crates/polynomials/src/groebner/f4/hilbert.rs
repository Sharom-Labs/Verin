//! The dimensions of the quotient by a homogeneous ideal, by degree.

use super::pace::{Pace, Stop};

/// A polynomial in one variable, the constant first; `None` after an
/// overflow.
type Series = Option<Vec<i128>>;

/// Degrees beyond this are not worth the time.
const LARGEST_DEGREE: u64 = 2000;

/// `left + sign * t^shift * right` up to the degree of `left`.
fn add(left: Series, right: &Series, shift: usize, sign: i128) -> Series {
    let (mut left, right) = (left?, right.as_ref()?);
    let length = left.len().saturating_sub(shift);
    for (index, coefficient) in right.iter().enumerate().take(length) {
        let slot = &mut left[index + shift];
        *slot = slot.checked_add(sign * coefficient)?;
    }
    Some(left)
}

/// The product with `1 - t^degree`.
fn times(series: Series, degree: usize) -> Series {
    let factor = series.clone();
    add(series, &factor, degree, -1)
}

fn one(top: usize) -> Series {
    let mut series = vec![0; top + 1];
    series[0] = 1;
    Some(series)
}

fn degree(exponents: &[u32]) -> usize {
    exponents.iter().map(|&e| e as usize).sum()
}

/// The numerator of the Hilbert series of the quotient by a monomial ideal,
/// up to the degree `top`, by `N(I) = N(I + (x)) + t^k N(I : x)` for a power
/// `x` of a variable, of degree `k`.
fn numerator(mut generators: Vec<Vec<u32>>, top: usize, pace: &Pace<'_>) -> Result<Series, Stop> {
    generators.sort_by_key(|generator| degree(generator));
    let mut minimal: Vec<Vec<u32>> = Vec::new();
    for generator in generators {
        pace.charge(8 * (1 + minimal.len()) as u64)?;
        let divides = |m: &Vec<u32>| m.iter().zip(&generator).all(|(a, b)| a <= b);
        if !minimal.iter().any(divides) {
            minimal.push(generator);
        }
    }
    let count = |variable: usize| minimal.iter().filter(|m| m[variable] > 0).count();
    let variables = minimal.first().map_or(0, Vec::len);
    let Some(variable) = (0..variables).max_by_key(|&v| count(v)) else {
        return Ok(one(top));
    };
    if count(variable) <= 1 {
        // The generators are coprime.
        pace.charge(2 * (1 + minimal.len() as u64) * (1 + top as u64))?;
        let product = minimal
            .iter()
            .fold(one(top), |series, m| times(series, degree(m)));
        return Ok(product);
    }
    // A power that about half of the generators with this variable have.
    let mut powers: Vec<u32> = minimal
        .iter()
        .map(|m| m[variable])
        .filter(|&power| power > 0)
        .collect();
    powers.sort_unstable();
    let power = powers[powers.len() / 2]
        .min(powers[powers.len() - 1] - 1)
        .max(1);
    let mut with: Vec<Vec<u32>> = minimal
        .iter()
        .filter(|m| m[variable] < power)
        .cloned()
        .collect();
    let mut pivot = vec![0; variables];
    pivot[variable] = power;
    with.push(pivot);
    let mut quotient = minimal;
    for m in &mut quotient {
        m[variable] = m[variable].saturating_sub(power);
    }
    let shift = power as usize;
    let with = numerator(with, top, pace)?;
    if top < shift {
        return Ok(with);
    }
    let rest = numerator(quotient, top - shift, pace)?;
    Ok(add(with, &rest, shift, 1))
}

/// The Hilbert function of the quotient by a homogeneous ideal, as the
/// numerator of its series over `(1 - t)^n`, without zeros at the end.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Hilbert(Vec<i128>);

impl Hilbert {
    /// That of the ideal with these leading monomials, whose exponents come
    /// without a total degree. `None` when its numbers are too large.
    pub(super) fn of(leads: &[Vec<u32>], pace: &Pace<'_>) -> Result<Option<Hilbert>, Stop> {
        // The degree of the numerator is at most that of the least common
        // multiple of all generators.
        let variables = leads.first().map_or(0, Vec::len);
        let largest = |variable: usize| leads.iter().map(|lead| u64::from(lead[variable])).max();
        let top: u64 = (0..variables).filter_map(largest).sum();
        if top > LARGEST_DEGREE {
            return Ok(None);
        }
        let Some(mut series) = numerator(leads.to_vec(), top as usize, pace)? else {
            return Ok(None);
        };
        while series.last() == Some(&0) {
            series.pop();
        }
        Ok(Some(Hilbert(series)))
    }

    /// How many leading monomials of a degree are missing in `leads`, which
    /// belong to elements of the ideal and have all those of lower degrees.
    /// Negative if the ideal is another one. `None` after an overflow.
    pub(super) fn missing(
        &self,
        leads: Vec<Vec<u32>>,
        variables: usize,
        degree: u64,
        pace: &Pace<'_>,
    ) -> Result<Option<i128>, Stop> {
        if degree > LARGEST_DEGREE {
            return Ok(None);
        }
        let top = degree as usize;
        let mut known = self.0.clone();
        known.resize(top + 1, 0);
        let difference = add(numerator(leads, top, pace)?, &Some(known), 0, -1);
        Ok(expanded(difference, variables).map(|series| series[top]))
    }
}

/// The series divided by `(1 - t)^variables`.
fn expanded(series: Series, variables: usize) -> Series {
    let mut series = series?;
    for _ in 0..variables {
        for index in 1..series.len() {
            series[index] = series[index].checked_add(series[index - 1])?;
        }
    }
    Some(series)
}

/// For each degree up to `top`, whether the quotient by the ideal with these
/// leading monomials has the dimension that generic forms of the degrees
/// `forms` give. Empty when there are more forms than variables or the
/// numbers are too large. The exponents come without a total degree.
pub(super) fn generic(
    leads: Vec<Vec<u32>>,
    forms: &[u64],
    top: u64,
    pace: &Pace<'_>,
) -> Result<Vec<bool>, Stop> {
    let variables = leads.first().map_or(0, Vec::len);
    if forms.len() > variables || top > LARGEST_DEGREE {
        return Ok(Vec::new());
    }
    let top = top as usize;
    let expected = forms.iter().fold(one(top), |series, &form| {
        // Beyond `top` the degree makes no difference.
        times(series, form.min(top as u64 + 1) as usize)
    });
    let difference = add(numerator(leads, top, pace)?, &expected, 0, -1);
    let Some(difference) = expanded(difference, variables) else {
        return Ok(Vec::new());
    };
    Ok(difference
        .iter()
        .map(|&coefficient| coefficient == 0)
        .collect())
}
