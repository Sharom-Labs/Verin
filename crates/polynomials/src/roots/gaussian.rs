//! Complex rationals: points and directions of segments.

use verin_arithmetic::Rational;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Gaussian {
    pub(super) real: Rational,
    pub(super) imaginary: Rational,
}

impl Gaussian {
    pub(super) fn new(real: Rational, imaginary: Rational) -> Gaussian {
        Gaussian { real, imaginary }
    }
}
