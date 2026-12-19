//! An OSR integrand pattern compiled for matching Verin expressions:
//! process-wide data (no workspace handles), built once per process.
//!
//! OSR patterns are binary, left-nested, and spelled with OpenMath
//! symbols; Verin's canonical forms are n-ary sums and products with one
//! numeric coefficient, reciprocal spellings as powers (`sec u` is
//! `(cos u)^-1`), and `sqrt u` as `u^(1/2)`. Compiling flattens and
//! respells the pattern so that it meets those forms. A pattern that
//! still differs only misses matches: every match is confirmed by
//! rebuilding the instance through construction and comparing it with the
//! integrand (see `matching`), so the matcher never decides soundness.

use verin_osr::Term;

/// A fraction with a positive denominator, in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Number {
    pub(crate) numerator: i64,
    pub(crate) denominator: i64,
}

impl Number {
    pub(crate) const ONE: Number = Number::integer(1);
    pub(crate) const ZERO: Number = Number::integer(0);

    pub(crate) const fn integer(n: i64) -> Number {
        Number {
            numerator: n,
            denominator: 1,
        }
    }

    fn new(numerator: i64, denominator: i64) -> Option<Number> {
        if denominator == 0 {
            return None;
        }
        let (mut a, mut b) = (numerator.unsigned_abs(), denominator.unsigned_abs());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        let g = i64::try_from(a.max(1)).ok()?;
        let sign = denominator.signum();
        Some(Number {
            numerator: (numerator / g).checked_mul(sign)?,
            denominator: (denominator / g).checked_mul(sign)?,
        })
    }

    fn add(self, other: Number) -> Option<Number> {
        Number::new(
            self.numerator
                .checked_mul(other.denominator)?
                .checked_add(other.numerator.checked_mul(self.denominator)?)?,
            self.denominator.checked_mul(other.denominator)?,
        )
    }

    fn multiply(self, other: Number) -> Option<Number> {
        Number::new(
            self.numerator.checked_mul(other.numerator)?,
            self.denominator.checked_mul(other.denominator)?,
        )
    }

    fn power(self, exponent: i64) -> Option<Number> {
        if exponent < 0 && self.numerator == 0 {
            return None;
        }
        let base = if exponent < 0 {
            Number::new(self.denominator, self.numerator)?
        } else {
            self
        };
        let mut result = Number::ONE;
        for _ in 0..exponent.unsigned_abs().min(64) {
            result = result.multiply(base)?;
        }
        (exponent.unsigned_abs() <= 64).then_some(result)
    }
}

/// A Verin function a pattern calls, by its registered name.
pub(crate) type FunctionName = &'static str;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Pattern {
    /// A rule variable, by its index in the rule's variable list.
    Variable(usize),
    /// The integration variable.
    Bound,
    Number(Number),
    /// `pi` and other constants: a call of a function without arguments.
    Constant(FunctionName),
    /// A function call other than a sum or a product.
    Call(FunctionName, Vec<Pattern>),
    /// `base^exponent`.
    Power(Box<Pattern>, Box<Pattern>),
    /// A sum: a numeric constant term and the other terms.
    Sum(Number, Vec<Pattern>),
    /// A product: a numeric coefficient and the other factors.
    Product(Number, Vec<Pattern>),
}

/// The Verin name of an OpenMath function symbol of the fragment, for the
/// functions Verin has as nodes.
pub(crate) fn function_name(cd: &str, name: &str) -> Option<FunctionName> {
    Some(match (cd, name) {
        ("transc1", "ln") => "log",
        ("transc1", "exp") => "exp",
        ("transc1", "sin") => "sin",
        ("transc1", "cos") => "cos",
        ("transc1", "tan") => "tan",
        ("transc1", "arcsin") => "arcsin",
        ("transc1", "arccos") => "arccos",
        ("transc1", "arctan") => "arctan",
        ("transc1", "sinh") => "sinh",
        ("transc1", "cosh") => "cosh",
        ("transc1", "tanh") => "tanh",
        ("transc1", "arcsinh") => "arsinh",
        ("transc1", "arccosh") => "arcosh",
        ("transc1", "arctanh") => "artanh",
        ("arith1", "abs") => "abs",
        _ => return None,
    })
}

/// Every Verin function a pattern can call, for sets of them as bits.
pub(crate) const FUNCTIONS: [FunctionName; 15] = [
    "log", "exp", "sin", "cos", "tan", "arcsin", "arccos", "arctan", "sinh", "cosh", "tanh",
    "arsinh", "arcosh", "artanh", "abs",
];

/// The bit of `f` in a set of [`FUNCTIONS`].
fn bit(f: FunctionName) -> u32 {
    let index = FUNCTIONS
        .iter()
        .position(|g| *g == f)
        .expect("every function a pattern calls is listed");
    1 << index
}

/// The Verin functions a pattern symbol `cd#name` compiles to calls of, as
/// bits of [`FUNCTIONS`].
pub(crate) fn call_bits(cd: &str, name: &str) -> u32 {
    if let Some(f) = function_name(cd, name) {
        bit(f)
    } else if let Some((numerator, denominator)) = spelling(cd, name) {
        numerator.map_or(0, bit) | bit(denominator)
    } else {
        0
    }
}

/// Reciprocal spellings: `sec u = (cos u)^-1`; `cot u = cos u · (sin u)^-1`
/// (numerator, denominator; Verin's construction writes them so).
fn spelling(cd: &str, name: &str) -> Option<(Option<FunctionName>, FunctionName)> {
    Some(match (cd, name) {
        ("transc1", "sec") => (None, "cos"),
        ("transc1", "csc") => (None, "sin"),
        ("transc1", "cot") => (Some("cos"), "sin"),
        ("transc1", "sech") => (None, "cosh"),
        ("transc1", "csch") => (None, "sinh"),
        ("transc1", "coth") => (Some("cosh"), "sinh"),
        _ => return None,
    })
}

/// Compiles `term` (inside `int(λx. ·)`, `bound` the name of `x`), with
/// `variables` the rule's variables other than `x`. `None` when the term
/// uses something without a Verin form (the rule is then not used).
pub(crate) fn compile(term: &Term, bound: &str, variables: &[String]) -> Option<Pattern> {
    let mut pattern = compile_inner(term, bound, variables)?;
    order_for_matching(&mut pattern);
    Some(pattern)
}

fn compile_inner(term: &Term, bound: &str, variables: &[String]) -> Option<Pattern> {
    let pattern = match term {
        Term::Variable(name) if name == bound => Pattern::Bound,
        Term::Variable(name) => Pattern::Variable(variables.iter().position(|v| v == name)?),
        Term::Integer(n) => Pattern::Number(Number::integer(*n)),
        Term::Symbol(s) if s.is("nums1", "pi") => Pattern::Constant("pi"),
        Term::Apply(head, arguments) => {
            let compiled: Vec<Pattern> = arguments
                .iter()
                .map(|a| compile_inner(a, bound, variables))
                .collect::<Option<_>>()?;
            match (head.cd.as_str(), head.name.as_str(), compiled.as_slice()) {
                ("arith1", "plus", _) => sum(compiled)?,
                ("arith1", "minus", [a, b]) => sum(vec![
                    a.clone(),
                    product(vec![Pattern::Number(Number::integer(-1)), b.clone()])?,
                ])?,
                ("arith1", "times", _) => product(compiled)?,
                ("arith1", "power", [base, exponent]) => power(base.clone(), exponent.clone())?,
                ("arith1", "root", [radicand, Pattern::Number(n)]) if *n == Number::integer(2) => {
                    power(radicand.clone(), Pattern::Number(Number::new(1, 2)?))?
                }
                (cd, name, [argument]) => {
                    if let Some(function) = function_name(cd, name) {
                        Pattern::Call(function, vec![argument.clone()])
                    } else {
                        let (numerator, denominator) = spelling(cd, name)?;
                        let reciprocal = power(
                            Pattern::Call(denominator, vec![argument.clone()]),
                            Pattern::Number(Number::integer(-1)),
                        )?;
                        match numerator {
                            None => reciprocal,
                            Some(f) => {
                                product(vec![Pattern::Call(f, vec![argument.clone()]), reciprocal])?
                            }
                        }
                    }
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(pattern)
}

/// Try constrained patterns first, keeping the order within each group.
/// Do this after flattening and rewriting powers, which can change whether
/// a subpattern is a bare variable.
fn order_for_matching(pattern: &mut Pattern) {
    match pattern {
        Pattern::Call(_, parts) => parts.iter_mut().for_each(order_for_matching),
        Pattern::Sum(_, parts) | Pattern::Product(_, parts) => {
            parts.sort_by_key(|p| matches!(p, Pattern::Variable(_)));
            parts.iter_mut().for_each(order_for_matching);
        }
        Pattern::Power(base, exponent) => {
            order_for_matching(base);
            order_for_matching(exponent);
        }
        _ => {}
    }
}

fn sum(parts: Vec<Pattern>) -> Option<Pattern> {
    let mut constant = Number::ZERO;
    let mut terms = Vec::new();
    for part in parts {
        match part {
            Pattern::Number(n) => constant = constant.add(n)?,
            Pattern::Sum(c, inner) => {
                constant = constant.add(c)?;
                terms.extend(inner);
            }
            other => terms.push(other),
        }
    }
    Some(match terms.len() {
        0 => Pattern::Number(constant),
        1 if constant == Number::ZERO => terms.pop()?,
        _ => Pattern::Sum(constant, terms),
    })
}

fn product(parts: Vec<Pattern>) -> Option<Pattern> {
    let mut coefficient = Number::ONE;
    let mut factors = Vec::new();
    for part in parts {
        match part {
            Pattern::Number(n) => coefficient = coefficient.multiply(n)?,
            Pattern::Product(c, inner) => {
                coefficient = coefficient.multiply(c)?;
                factors.extend(inner);
            }
            other => factors.push(other),
        }
    }
    if coefficient == Number::ZERO {
        return Some(Pattern::Number(Number::ZERO));
    }
    Some(match factors.len() {
        0 => Pattern::Number(coefficient),
        1 if coefficient == Number::ONE => factors.pop()?,
        _ => Pattern::Product(coefficient, factors),
    })
}

/// Integer powers of numbers fold, integer powers of products distribute,
/// and integer powers of integer powers multiply, as Verin's construction
/// does for integer exponents.
fn power(base: Pattern, exponent: Pattern) -> Option<Pattern> {
    let integer = match &exponent {
        Pattern::Number(n) if n.denominator == 1 => Some(n.numerator),
        _ => None,
    };
    Some(match (base, integer) {
        (base, Some(1)) => base,
        (Pattern::Number(b), Some(k)) => Pattern::Number(b.power(k)?),
        (Pattern::Product(c, factors), Some(k)) => {
            let mut parts = vec![Pattern::Number(c.power(k)?)];
            for factor in factors {
                parts.push(power(factor, Pattern::Number(Number::integer(k)))?);
            }
            product(parts)?
        }
        (Pattern::Power(inner, inner_exponent), Some(k)) => match *inner_exponent {
            // (u^e)^k = u^(e·k) for an integer k, whatever e is.
            Pattern::Number(e) => power(*inner, Pattern::Number(e.multiply(Number::integer(k))?))?,
            other => Pattern::Power(
                Box::new(Pattern::Power(inner, Box::new(other))),
                Box::new(exponent),
            ),
        },
        // (u^e)^k = u^(e·k) for integers e and k: a symbolic k must be an
        // integer for the rule to apply (V1-E-005), so `sec(u)^n` matches
        // Verin's `cos(u)^(-n)`.
        (Pattern::Power(inner, inner_exponent), None) if matches!(*inner_exponent, Pattern::Number(e) if e.denominator == 1) =>
        {
            let Pattern::Number(e) = *inner_exponent else {
                unreachable!()
            };
            Pattern::Power(
                inner,
                Box::new(product(vec![Pattern::Number(e), exponent])?),
            )
        }
        (base, _) => Pattern::Power(Box::new(base), Box::new(exponent)),
    })
}
