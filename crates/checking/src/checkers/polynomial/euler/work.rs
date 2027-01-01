//! What an exact comparison will cost, from the numbers of terms alone. The
//! core brings sums to the product of their denominators without reducing it,
//! so a sum of ten fractions can have a numerator of millions of terms.
use crate::core::derivative::{Input, Oscillation};
use crate::core::euler::{Side, Term, Wave};

/// Bounds of the terms and the total degree of a polynomial.
#[derive(Clone, Copy)]
struct Size {
    terms: f64,
    degree: f64,
}

const ONE: Size = Size {
    terms: 1.0,
    degree: 0.0,
};
const SYMBOL: Size = Size {
    terms: 1.0,
    degree: 1.0,
};
/// The sum or difference of `exp(x)` and `exp(-x)`, as a polynomial.
const WAVE: Size = Size {
    terms: 2.0,
    degree: 2.0,
};

#[derive(Clone, Copy)]
struct Fraction {
    top: Size,
    bottom: Size,
}

fn whole(top: Size) -> Fraction {
    Fraction { top, bottom: ONE }
}

pub(super) struct Work {
    variables: f64,
    /// Products of terms so far.
    pub(super) total: f64,
}

impl Work {
    pub(super) fn new(variables: usize) -> Work {
        Work {
            variables: variables as f64,
            total: 0.0,
        }
    }

    /// Never more terms than there are monomials of the degree.
    fn bounded(&self, terms: f64, degree: f64) -> Size {
        let mut monomials = 1.0;
        let mut k = 1.0;
        while k <= self.variables && monomials < terms {
            monomials *= (degree + k) / k;
            k += 1.0;
        }
        Size {
            terms: terms.min(monomials),
            degree,
        }
    }

    fn times(&mut self, a: Size, b: Size) -> Size {
        let products = a.terms * b.terms;
        self.total += products;
        self.bounded(products, a.degree + b.degree)
    }

    fn sum(&mut self, a: Fraction, b: Fraction) -> Fraction {
        let (left, right) = (self.times(a.top, b.bottom), self.times(b.top, a.bottom));
        Fraction {
            top: self.bounded(left.terms + right.terms, left.degree.max(right.degree)),
            bottom: self.times(a.bottom, b.bottom),
        }
    }

    fn product(&mut self, a: Fraction, b: Fraction) -> Fraction {
        Fraction {
            top: self.times(a.top, b.top),
            bottom: self.times(a.bottom, b.bottom),
        }
    }

    fn quotient(&mut self, a: Fraction, b: Fraction) -> Fraction {
        let inverse = Fraction {
            top: b.bottom,
            bottom: b.top,
        };
        self.product(a, inverse)
    }

    fn power(&mut self, a: Fraction, n: i64) -> Fraction {
        let (mut result, mut square) = (whole(ONE), a);
        let mut rest = n.unsigned_abs();
        while rest > 0 {
            if rest % 2 == 1 {
                result = self.product(result, square);
            }
            rest /= 2;
            if rest > 0 {
                square = self.product(square, square);
            }
        }
        if n < 0 {
            self.quotient(whole(ONE), result)
        } else {
            result
        }
    }

    /// The sizes of a function and of its derivative.
    fn derivative(&mut self, e: &Input) -> (Fraction, Fraction) {
        let wave = |f: &Oscillation| match f {
            Oscillation::Exp => whole(SYMBOL),
            Oscillation::Sin | Oscillation::Cos => Fraction {
                top: WAVE,
                bottom: SYMBOL,
            },
        };
        match e {
            Input::Constant(_) => (whole(ONE), whole(ONE)),
            Input::Symbol(_) => (whole(SYMBOL), whole(ONE)),
            Input::Wave(f, _) => (wave(f), wave(f)),
            Input::Chain(f, _, a) => {
                let slope = self.derivative(a).1;
                (wave(f), self.product(wave(f), slope))
            }
            Input::Log(_, a) => {
                let (value, slope) = self.derivative(a);
                (whole(SYMBOL), self.quotient(slope, value))
            }
            Input::Add(a, b) => {
                let (a, b) = (self.derivative(a), self.derivative(b));
                (self.sum(a.0, b.0), self.sum(a.1, b.1))
            }
            Input::Product(a, b) => {
                let (a, b) = (self.derivative(a), self.derivative(b));
                let (left, right) = (self.product(a.1, b.0), self.product(a.0, b.1));
                (self.product(a.0, b.0), self.sum(left, right))
            }
            Input::Quotient(a, b) => {
                let (a, b) = (self.derivative(a), self.derivative(b));
                let (left, right) = (self.product(a.1, b.0), self.product(a.0, b.1));
                let (top, square) = (self.sum(left, right), self.power(b.0, 2));
                (self.quotient(a.0, b.0), self.quotient(top, square))
            }
            Input::Power(a, n) => {
                let (value, slope) = self.derivative(a);
                let lower = self.power(value, n.saturating_sub(1));
                (self.power(value, *n), self.product(lower, slope))
            }
        }
    }

    fn term(&mut self, e: &Term) -> Fraction {
        match e {
            Term::Constant(_) => whole(ONE),
            Term::Symbol(_) => whole(SYMBOL),
            Term::Wave(w, _) => match w {
                Wave::Exp => whole(SYMBOL),
                Wave::Tan | Wave::Tanh => Fraction {
                    top: WAVE,
                    bottom: WAVE,
                },
                Wave::Sin | Wave::Cos | Wave::Sinh | Wave::Cosh => Fraction {
                    top: WAVE,
                    bottom: SYMBOL,
                },
            },
            Term::Add(a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                self.sum(a, b)
            }
            Term::Multiply(a, b) => {
                let (a, b) = (self.term(a), self.term(b));
                self.product(a, b)
            }
            Term::Power(a, n) => {
                let a = self.term(a);
                self.power(a, *n)
            }
        }
    }

    /// The comparison of the derivative of `answer` with `integrand`.
    pub(super) fn compare(&mut self, answer: &Input, integrand: &Side) {
        let slope = self.derivative(answer).1;
        let mut side = integrand;
        while let Side::UnlessEqual(inner, left, right) = side {
            self.term(left);
            self.term(right);
            side = inner;
        }
        if let Side::Value(e) = side {
            let value = self.term(e);
            self.times(slope.top, value.bottom);
            self.times(value.top, slope.bottom);
        }
    }
}
