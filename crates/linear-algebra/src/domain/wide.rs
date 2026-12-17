//! Integers held in an `i128` while they fit, so the common case does no
//! allocation; anything larger is an arbitrary-precision [`Integer`].
//! Every value is kept in that normal form (`Small` exactly when it fits).

use cedar_execution::Run;
use cedar_kernel::{Error, Integer};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Wide {
    Small(i128),
    Big(Box<Integer>),
}

impl Wide {
    pub(crate) const ZERO: Wide = Wide::Small(0);
    pub(crate) const ONE: Wide = Wide::Small(1);

    pub(crate) fn from_integer(value: &Integer) -> Wide {
        match value.to_i128() {
            Some(small) => Wide::Small(small),
            None => Wide::Big(Box::new(value.clone())),
        }
    }

    fn from_big(value: Integer) -> Wide {
        match value.to_i128() {
            Some(small) => Wide::Small(small),
            None => Wide::Big(Box::new(value)),
        }
    }

    pub(crate) fn to_integer(&self) -> Integer {
        match self {
            Wide::Small(value) => Integer::from_i128(*value),
            Wide::Big(value) => (**value).clone(),
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        matches!(self, Wide::Small(0))
    }

    pub(crate) fn is_one(&self) -> bool {
        matches!(self, Wide::Small(1))
    }

    pub(crate) fn negate(&self) -> Wide {
        match self {
            Wide::Small(value) => match value.checked_neg() {
                Some(negated) => Wide::Small(negated),
                None => Wide::from_big(Integer::from_i128(*value).negate()),
            },
            Wide::Big(value) => Wide::from_big(value.negate()),
        }
    }

    pub(crate) fn add(&self, other: &Wide) -> Wide {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let Some(sum) = a.checked_add(*b)
        {
            return Wide::Small(sum);
        }
        Wide::from_big(self.to_integer().add(&other.to_integer()))
    }

    pub(crate) fn subtract(&self, other: &Wide) -> Wide {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let Some(difference) = a.checked_sub(*b)
        {
            return Wide::Small(difference);
        }
        Wide::from_big(self.to_integer().subtract(&other.to_integer()))
    }

    pub(crate) fn multiply(&self, other: &Wide, run: &Run) -> Result<Wide, Error> {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let Some(product) = a.checked_mul(*b)
        {
            return Ok(Wide::Small(product));
        }
        Ok(Wide::from_big(
            self.to_integer().multiply(&other.to_integer(), run)?,
        ))
    }

    /// `self / divisor` if it divides exactly (`divisor` nonzero).
    pub(crate) fn divide_exact(&self, divisor: &Wide, run: &Run) -> Result<Option<Wide>, Error> {
        if let (Wide::Small(a), Wide::Small(b)) = (self, divisor)
            && *b != 0
            && let (Some(quotient), Some(remainder)) = (a.checked_div(*b), a.checked_rem(*b))
        {
            return Ok((remainder == 0).then_some(Wide::Small(quotient)));
        }
        let (quotient, remainder) = self.to_integer().divide_floor(&divisor.to_integer(), run)?;
        Ok(remainder.is_zero().then(|| Wide::from_big(quotient)))
    }

    pub(crate) fn gcd(&self, other: &Wide, run: &Run) -> Result<Wide, Error> {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let (Some(mut a), Some(mut b)) = (a.checked_abs(), b.checked_abs())
        {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            return Ok(Wide::Small(a));
        }
        Ok(Wide::from_big(
            self.to_integer().gcd(&other.to_integer(), run)?,
        ))
    }
}
