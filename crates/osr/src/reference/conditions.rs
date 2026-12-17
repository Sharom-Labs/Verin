//! Deciding closed conditions by exact rational arithmetic (V1-R-005d,
//! Lean `OSR.Cond.decide?`): integers with `+`, `-`, `×`, `÷`, unary minus,
//! and integer powers. Anything else, a division by zero, or a power of
//! zero to a negative exponent leaves the condition undecided. So does an
//! intermediate value beyond 128 bits (the reference uses unbounded
//! rationals; undecided is the safe direction: the rule is not applied).

use crate::term::Term;

/// A reduced fraction with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fraction {
    numerator: i128,
    denominator: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

impl Fraction {
    fn new(numerator: i128, denominator: i128) -> Option<Fraction> {
        if denominator == 0 {
            return None;
        }
        let g = gcd(numerator, denominator).max(1);
        let sign = if denominator < 0 { -1 } else { 1 };
        Some(Fraction {
            numerator: numerator.checked_div(g)?.checked_mul(sign)?,
            denominator: denominator.checked_div(g)?.checked_mul(sign)?,
        })
    }

    fn integer(value: i64) -> Fraction {
        Fraction {
            numerator: value.into(),
            denominator: 1,
        }
    }

    fn add(self, other: Fraction) -> Option<Fraction> {
        Fraction::new(
            self.numerator
                .checked_mul(other.denominator)?
                .checked_add(other.numerator.checked_mul(self.denominator)?)?,
            self.denominator.checked_mul(other.denominator)?,
        )
    }

    fn multiply(self, other: Fraction) -> Option<Fraction> {
        Fraction::new(
            self.numerator.checked_mul(other.numerator)?,
            self.denominator.checked_mul(other.denominator)?,
        )
    }

    fn negate(self) -> Option<Fraction> {
        Fraction::new(self.numerator.checked_neg()?, self.denominator)
    }

    fn reciprocal(self) -> Option<Fraction> {
        Fraction::new(self.denominator, self.numerator)
    }

    fn power(self, exponent: Fraction) -> Option<Fraction> {
        if exponent.denominator != 1 {
            return None;
        }
        let n = exponent.numerator;
        if n < 0 && self.numerator == 0 {
            return None;
        }
        let base = if n < 0 { self.reciprocal()? } else { self };
        let mut result = Fraction::integer(1);
        for _ in 0..n.unsigned_abs().min(4096) {
            result = result.multiply(base)?;
        }
        (n.unsigned_abs() <= 4096).then_some(result)
    }

    fn less_than(self, other: Fraction) -> Option<bool> {
        Some(
            self.numerator.checked_mul(other.denominator)?
                < other.numerator.checked_mul(self.denominator)?,
        )
    }
}

fn value(term: &Term) -> Option<Fraction> {
    match term {
        Term::Integer(n) => Some(Fraction::integer(*n)),
        Term::Apply(head, arguments) if head.cd == "arith1" => {
            let values: Vec<Fraction> = arguments.iter().map(value).collect::<Option<_>>()?;
            match (head.name.as_str(), values.as_slice()) {
                ("plus", [a, b]) => a.add(*b),
                ("minus", [a, b]) => a.add(b.negate()?),
                ("times", [a, b]) => a.multiply(*b),
                ("divide", [a, b]) => a.multiply(b.reciprocal()?),
                ("unary_minus", [a]) => a.negate(),
                ("power", [a, b]) => a.power(*b),
                _ => None,
            }
        }
        _ => None,
    }
}

/// `Some(true)`, `Some(false)`, or `None` when undecided.
pub fn decide(condition: &Term) -> Option<bool> {
    let Term::Apply(head, arguments) = condition else {
        return None;
    };
    let pair = || -> Option<(Fraction, Fraction)> {
        match arguments.as_slice() {
            [a, b] => Some((value(a)?, value(b)?)),
            _ => None,
        }
    };
    match (head.cd.as_str(), head.name.as_str()) {
        ("relation1", "neq") => pair().map(|(a, b)| a != b),
        ("relation1", "eq") => pair().map(|(a, b)| a == b),
        ("relation1", "gt") => pair().and_then(|(a, b)| b.less_than(a)),
        ("relation1", "geq") => pair().and_then(|(a, b)| Some(a == b || b.less_than(a)?)),
        ("logic1", "or") => match arguments.as_slice() {
            [p, q] => match (decide(p), decide(q)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            _ => None,
        },
        ("set1", "in") => match arguments.as_slice() {
            [a, Term::Symbol(set)] if set.is("setname1", "Z") => {
                value(a).map(|v| v.denominator == 1)
            }
            _ => None,
        },
        _ => None,
    }
}
