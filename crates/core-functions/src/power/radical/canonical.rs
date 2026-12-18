//! The canonical form of `c · ∏ rᵢ^eᵢ` for positive rationals `rᵢ` and
//! rational `eᵢ`: `c' · ∏ m_f^f` with one factor per distinct exponent
//! `0 < f < 1`, the bases `m_f > 1` pairwise coprime integers whose atoms
//! (primes, within the budget) each occur once. Per atom the exponents add;
//! the integer part goes to the coefficient and the fraction picks the group.

use verin_arithmetic::{Integer, Rational};
use verin_kernel::{Ctx, Error};

use super::atoms::{Atom, Atoms};
use crate::exact;

/// `coefficient · ∏ base^exponent`, exponents strictly increasing in `(0, 1)`.
pub struct Canonical {
    pub coefficient: Rational,
    pub powers: Vec<(Integer, Rational)>,
}

/// The canonical form of `coefficient · ∏ base^exponent` for positive
/// rational bases, or `None` when an input or the coefficient exceeds the
/// exact-number budget.
pub fn canonical(
    ctx: &Ctx<'_>,
    coefficient: Rational,
    radicals: &[(Rational, Rational)],
) -> Result<Option<Canonical>, Error> {
    let mut atoms = Atoms::default();
    for (base, exponent) in radicals {
        if !exact::fits(base) || base.signum() <= 0 {
            return Ok(None);
        }
        atoms.add(ctx, base.numerator(), exponent)?;
        atoms.add(ctx, base.denominator(), &exponent.negate())?;
    }
    let mut coefficient = coefficient;
    let mut groups: Vec<(Rational, Integer)> = Vec::new();
    for Atom {
        value, exponent, ..
    } in atoms.list
    {
        let (whole, remainder) = exponent
            .numerator()
            .divide_floor(exponent.denominator(), ctx.run())?;
        if !whole.is_zero() {
            let Some(factor) = whole_power(ctx, &value, &whole)? else {
                return Ok(None);
            };
            coefficient = coefficient.multiply(&factor, ctx.run())?;
            if !exact::fits(&coefficient) {
                return Ok(None);
            }
        }
        if remainder.is_zero() {
            continue;
        }
        let fraction = Rational::new(remainder, exponent.denominator().clone(), ctx.run())?;
        // Kept in increasing order of exponent.
        let position = groups.partition_point(|(group, _)| *group < fraction);
        match groups.get_mut(position) {
            Some((group, base)) if *group == fraction => {
                *base = base.multiply(&value, ctx.run())?
            }
            _ => groups.insert(position, (fraction, value)),
        }
    }
    Ok(Some(Canonical {
        coefficient,
        powers: groups
            .into_iter()
            .map(|(exponent, base)| (base, exponent))
            .collect(),
    }))
}

/// `value^whole` for an atom `value > 1`, or `None` beyond the budget.
fn whole_power(ctx: &Ctx<'_>, value: &Integer, whole: &Integer) -> Result<Option<Rational>, Error> {
    let Some(index) = whole.to_i64() else {
        return Ok(None);
    };
    if index.unsigned_abs() > exact::LIMIT / (value.bit_length() - 1).max(1) {
        return Ok(None);
    }
    let base = Rational::from_integer(value.clone());
    Ok(Some(base.power(index, ctx.run()).map_err(Error::from)?))
}
