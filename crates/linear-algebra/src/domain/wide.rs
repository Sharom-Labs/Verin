//! Integers held in an `i128` while they fit, so the common case does no
//! allocation; anything larger is an arbitrary-precision [`Integer`].
//! Every value is kept in that normal form (`Small` exactly when it fits).

use std::borrow::Cow;

use verin_execution::Run;
use verin_kernel::{Error, Integer};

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

    /// The value as an [`Integer`], borrowed when it is already one.
    fn view(&self) -> Cow<'_, Integer> {
        match self {
            Wide::Small(value) => Cow::Owned(Integer::from_i128(*value)),
            Wide::Big(value) => Cow::Borrowed(value),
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
        Wide::from_big(self.view().add(&other.view()))
    }

    pub(crate) fn subtract(&self, other: &Wide) -> Wide {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let Some(difference) = a.checked_sub(*b)
        {
            return Wide::Small(difference);
        }
        Wide::from_big(self.view().subtract(&other.view()))
    }

    pub(crate) fn multiply(&self, other: &Wide, run: &Run) -> Result<Wide, Error> {
        if let (Wide::Small(a), Wide::Small(b)) = (self, other)
            && let Some(product) = a.checked_mul(*b)
        {
            return Ok(Wide::Small(product));
        }
        Ok(Wide::from_big(self.view().multiply(&other.view(), run)?))
    }

    /// `self / divisor` if it divides exactly (`divisor` nonzero).
    pub(crate) fn divide_exact(&self, divisor: &Wide, run: &Run) -> Result<Option<Wide>, Error> {
        if let (Wide::Small(a), Wide::Small(b)) = (self, divisor) {
            if let (Ok(a), Ok(b)) = (i64::try_from(*a), i64::try_from(*b))
                && let Some(q) = a.checked_div(b)
            {
                return Ok((q * b == a).then_some(Wide::Small(i128::from(q))));
            }
            if let Some(q) = a.checked_div(*b) {
                // The product has the same sign as a and is no larger
                // than a in magnitude: no remainder division or overflow.
                return Ok((q * b == *a).then_some(Wide::Small(q)));
            }
        }
        let (quotient, remainder) = self.view().divide_floor(&divisor.view(), run)?;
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
        Ok(Wide::from_big(self.view().gcd(&other.view(), run)?))
    }
}
