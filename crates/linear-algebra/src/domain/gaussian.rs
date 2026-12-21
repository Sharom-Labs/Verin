//! Gaussian integers `re + im·ⅈ`, the coefficients of the entry domain.
//! Real values (`im = 0`) take the cheaper real paths.

use verin_execution::Run;
use verin_kernel::Error;

use super::wide::Wide;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Gaussian {
    pub(crate) re: Wide,
    pub(crate) im: Wide,
}

impl Gaussian {
    pub(crate) const ZERO: Gaussian = Gaussian {
        re: Wide::ZERO,
        im: Wide::ZERO,
    };
    pub(crate) const ONE: Gaussian = Gaussian {
        re: Wide::ONE,
        im: Wide::ZERO,
    };

    pub(crate) fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    pub(crate) fn is_one(&self) -> bool {
        self.re.is_one() && self.im.is_zero()
    }

    pub(crate) fn is_real(&self) -> bool {
        self.im.is_zero()
    }

    pub(crate) fn negate(&self) -> Gaussian {
        Gaussian {
            re: self.re.negate(),
            im: self.im.negate(),
        }
    }

    pub(crate) fn add(&self, other: &Gaussian) -> Gaussian {
        Gaussian {
            re: self.re.add(&other.re),
            im: if self.im.is_zero() && other.im.is_zero() {
                Wide::ZERO
            } else {
                self.im.add(&other.im)
            },
        }
    }

    pub(crate) fn subtract(&self, other: &Gaussian) -> Gaussian {
        Gaussian {
            re: self.re.subtract(&other.re),
            im: if self.im.is_zero() && other.im.is_zero() {
                Wide::ZERO
            } else {
                self.im.subtract(&other.im)
            },
        }
    }

    pub(crate) fn multiply(&self, other: &Gaussian, run: &Run) -> Result<Gaussian, Error> {
        if other.is_real() {
            return self.scale(&other.re, run);
        }
        if self.is_real() {
            return other.scale(&self.re, run);
        }
        if let (Wide::Small(a), Wide::Small(b), Wide::Small(c), Wide::Small(d)) =
            (&self.re, &self.im, &other.re, &other.im)
            && let Some(re) = a
                .checked_mul(*c)
                .zip(b.checked_mul(*d))
                .and_then(|(ac, bd)| ac.checked_sub(bd))
            && let Some(im) = a
                .checked_mul(*d)
                .zip(b.checked_mul(*c))
                .and_then(|(ad, bc)| ad.checked_add(bc))
        {
            return Ok(Gaussian {
                re: Wide::Small(re),
                im: Wide::Small(im),
            });
        }
        // Large parts: Gauss's three products, re = ac − bd and
        // im = (a + b)(c + d) − ac − bd.
        let ac = self.re.multiply(&other.re, run)?;
        let bd = self.im.multiply(&other.im, run)?;
        let cross = self
            .re
            .add(&self.im)
            .multiply(&other.re.add(&other.im), run)?;
        let re = ac.subtract(&bd);
        let im = cross.subtract(&ac).subtract(&bd);
        Ok(Gaussian { re, im })
    }

    /// `self·other − left·right`, in one pass while every part fits a word.
    pub(crate) fn multiply_subtract(
        &self,
        other: &Gaussian,
        left: &Gaussian,
        right: &Gaussian,
        run: &Run,
    ) -> Result<Gaussian, Error> {
        if let (
            Wide::Small(a),
            Wide::Small(b),
            Wide::Small(c),
            Wide::Small(d),
            Wide::Small(e),
            Wide::Small(f),
            Wide::Small(g),
            Wide::Small(h),
        ) = (
            &self.re, &self.im, &other.re, &other.im, &left.re, &left.im, &right.re, &right.im,
        ) && let Some(parts) = small_cross([*a, *b, *c, *d], [*e, *f, *g, *h])
        {
            return Ok(Gaussian {
                re: Wide::Small(parts.0),
                im: Wide::Small(parts.1),
            });
        }
        Ok(self
            .multiply(other, run)?
            .subtract(&left.multiply(right, run)?))
    }

    /// `self · factor` for an integer `factor`.
    pub(crate) fn scale(&self, factor: &Wide, run: &Run) -> Result<Gaussian, Error> {
        Ok(Gaussian {
            re: self.re.multiply(factor, run)?,
            im: if self.im.is_zero() {
                Wide::ZERO
            } else {
                self.im.multiply(factor, run)?
            },
        })
    }

    pub(crate) fn conjugate(&self) -> Gaussian {
        Gaussian {
            re: self.re.clone(),
            im: self.im.negate(),
        }
    }

    /// `re² + im²`.
    pub(crate) fn norm(&self, run: &Run) -> Result<Wide, Error> {
        Ok(self
            .re
            .multiply(&self.re, run)?
            .add(&self.im.multiply(&self.im, run)?))
    }

    fn divide_by_integer(&self, divisor: &Wide, run: &Run) -> Result<Option<Gaussian>, Error> {
        let Some(re) = self.re.divide_exact(divisor, run)? else {
            return Ok(None);
        };
        if self.im.is_zero() {
            return Ok(Some(Gaussian { re, im: Wide::ZERO }));
        }
        let Some(im) = self.im.divide_exact(divisor, run)? else {
            return Ok(None);
        };
        Ok(Some(Gaussian { re, im }))
    }
}

/// `(a + bi)(c + di) − (e + fi)(g + hi)` as `(re, im)`, if no step overflows.
#[inline]
fn small_cross([a, b, c, d]: [i128; 4], [e, f, g, h]: [i128; 4]) -> Option<(i128, i128)> {
    let re = a
        .checked_mul(c)?
        .checked_sub(b.checked_mul(d)?)?
        .checked_sub(e.checked_mul(g)?.checked_sub(f.checked_mul(h)?)?)?;
    let im = a
        .checked_mul(d)?
        .checked_add(b.checked_mul(c)?)?
        .checked_sub(e.checked_mul(h)?.checked_add(f.checked_mul(g)?)?)?;
    Some((re, im))
}

/// Reuses the conjugate and norm of one divisor across coefficient divisions.
pub(crate) struct Division<'a> {
    divisor: &'a Gaussian,
    complex: Option<(Gaussian, Wide)>,
}

impl<'a> Division<'a> {
    pub(crate) fn new(divisor: &'a Gaussian) -> Self {
        Self {
            divisor,
            complex: None,
        }
    }

    pub(crate) fn divide_exact(
        &mut self,
        value: &Gaussian,
        run: &Run,
    ) -> Result<Option<Gaussian>, Error> {
        if self.divisor.is_real() {
            return value.divide_by_integer(&self.divisor.re, run);
        }
        if self.complex.is_none() {
            self.complex = Some((self.divisor.conjugate(), self.divisor.norm(run)?));
        }
        let (conjugate, norm) = self.complex.as_ref().expect("prepared above");
        value.multiply(conjugate, run)?.divide_by_integer(norm, run)
    }
}

/// One divisor prepared for many exact divisions: an integer divides each
/// part; otherwise multiply by its conjugate and divide by its norm.
pub(crate) enum Prepared {
    One,
    Integer(Wide),
    Complex { conjugate: Gaussian, norm: Wide },
}

impl Prepared {
    pub(crate) fn new(divisor: &Gaussian, run: &Run) -> Result<Prepared, Error> {
        Ok(if divisor.is_one() {
            Prepared::One
        } else if divisor.is_real() {
            Prepared::Integer(divisor.re.clone())
        } else {
            Prepared::Complex {
                conjugate: divisor.conjugate(),
                norm: divisor.norm(run)?,
            }
        })
    }

    /// `value / divisor` if it divides exactly.
    #[inline]
    pub(crate) fn divide_exact(
        &self,
        value: Gaussian,
        run: &Run,
    ) -> Result<Option<Gaussian>, Error> {
        match self {
            Prepared::One => Ok(Some(value)),
            Prepared::Integer(divisor) => value.divide_by_integer(divisor, run),
            Prepared::Complex { conjugate, norm } => {
                value.multiply(conjugate, run)?.divide_by_integer(norm, run)
            }
        }
    }
}
