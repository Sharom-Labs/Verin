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
        if [&self.re, &self.im, &other.re, &other.im]
            .iter()
            .all(|part| matches!(part, Wide::Small(_)))
        {
            let re = self
                .re
                .multiply(&other.re, run)?
                .subtract(&self.im.multiply(&other.im, run)?);
            let im = self
                .re
                .multiply(&other.im, run)?
                .add(&self.im.multiply(&other.re, run)?);
            return Ok(Gaussian { re, im });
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

    /// `self / divisor` if it is a Gaussian integer (`divisor` nonzero).
    pub(crate) fn divide_exact(
        &self,
        divisor: &Gaussian,
        run: &Run,
    ) -> Result<Option<Gaussian>, Error> {
        if divisor.is_real() {
            return self.divide_by_integer(&divisor.re, run);
        }
        let numerator = self.multiply(&divisor.conjugate(), run)?;
        numerator.divide_by_integer(&divisor.norm(run)?, run)
    }

    fn divide_by_integer(&self, divisor: &Wide, run: &Run) -> Result<Option<Gaussian>, Error> {
        let Some(re) = self.re.divide_exact(divisor, run)? else {
            return Ok(None);
        };
        let Some(im) = self.im.divide_exact(divisor, run)? else {
            return Ok(None);
        };
        Ok(Some(Gaussian { re, im }))
    }
}
