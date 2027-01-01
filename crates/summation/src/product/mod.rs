//! Finite and infinite products of rational functions.
//!
//! `Π_{j=m}^{n-1} (j - s) = Γ(n-s)/Γ(m-s)` for every `s` that is not an
//! integer `≥ m`, also where both gamma functions have negative arguments:
//! `m - s` is no pole then, and neither is `n - s`. So a product is a
//! quotient of gamma functions at the roots of its factors, once the
//! integers are known where a factor vanishes or has a pole.
//!
//! The limit for `n → ∞` follows from `Γ(n+a)/Γ(n+b) ~ n^(a-b)`, NIST
//! Digital Library of Mathematical Functions, 5.11.12, and 5.8.5 for the
//! value where the product converges.

use verin_kernel::{Error, Integer, Rational};

use crate::field::{ConstantField, Field, Fraction, FunctionField, integer_roots};
use crate::infinite::growth::leading;
use crate::polynomial::{self, Polynomial};

/// `Π_{j=from}^{n-1} R(j) = scaleⁿ⁻ᵐ Π_q Π_s (Γ(n-s)/Γ(m-s))^e`, where `s`
/// runs through the roots of each irreducible factor `q` and `m = from`.
#[derive(Clone, Debug, PartialEq)]
pub struct GammaQuotient<E> {
    pub from: i64,
    pub scale: E,
    /// Monic irreducible factors and their exponents. For an integer root
    /// `s ≥ m` the quotient of gamma functions stands for
    /// `(-1)^(n-m) Γ(s-m+1)/Γ(s-n+1)`, for `n ≤ s`.
    pub factors: Vec<(Polynomial<E>, i64)>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FiniteProduct<E> {
    /// The product over `from ≤ j < n` for `n ≤ valid_to`, or for every `n`
    /// when that is `None`.
    pub value: GammaQuotient<E>,
    pub valid_to: Option<i64>,
    /// The index of the first factor that is zero: from the next `n` on
    /// the product is zero, as long as it is defined.
    pub zero_at: Option<i64>,
    /// The index of the first factor that is not defined: from the next
    /// `n` on the product is not either.
    pub undefined_at: Option<i64>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum InfiniteProduct<E> {
    /// `Π_q Π_s Γ(from-s)^(-e)`.
    Value(GammaQuotient<E>),
    /// The partial products tend to zero, or are zero from some index on.
    Zero,
    /// The magnitude of the partial products tends to infinity; `sign` is
    /// that of all partial products from some index on, zero when it
    /// alternates.
    Infinite { sign: i32 },
    /// The partial products tend to the value and its negative in turn.
    Alternating(GammaQuotient<E>),
    /// The factor at this index is not defined.
    Undefined { index: i64 },
    /// A constant that decides is not a rational number.
    Undecided,
}

/// `Π_{j=from}^{n-1} a(j)`. `poles` are integers where the factor is not
/// defined although the reduced fraction is.
pub fn finite_product<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    poles: &[i64],
    from: i64,
) -> Result<FiniteProduct<K::Element>, Error> {
    let k = f.constants;
    let first = |found: Vec<i64>| found.into_iter().filter(|index| *index >= from).min();
    let undefined_at = first(
        integer_roots(k, &a.denominator)?
            .into_iter()
            .chain(poles.iter().copied())
            .collect(),
    );
    if f.is_zero(a) {
        return Ok(FiniteProduct {
            value: GammaQuotient {
                from,
                scale: k.one(),
                factors: Vec::new(),
            },
            valid_to: Some(from),
            zero_at: Some(from),
            undefined_at,
        });
    }
    let zero_at = first(integer_roots(k, &a.numerator)?);
    let value = gamma_quotient(f, a, from)?;
    Ok(FiniteProduct {
        value,
        valid_to: match (zero_at, undefined_at) {
            (Some(x), Some(y)) => Some(x.min(y)),
            (x, y) => x.or(y),
        },
        zero_at,
        undefined_at,
    })
}

fn gamma_quotient<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    from: i64,
) -> Result<GammaQuotient<K::Element>, Error> {
    let k = f.constants;
    let mut factors = Vec::new();
    for (part, sign) in [(&a.numerator, 1), (&a.denominator, -1)] {
        for (factor, multiplicity) in k.factor(part)? {
            factors.push((factor, sign * multiplicity as i64));
        }
    }
    Ok(GammaQuotient {
        from,
        scale: a.numerator.leading_coefficient(k),
        factors,
    })
}

/// The check of a product: the value at the start is one, and consecutive
/// values have the quotient `a`. With `Γ(x+1) = x Γ(x)` the second is the
/// polynomial identity that the factors multiply to `a`. In Lean:
/// `Finset.prod_range_succ` and `Complex.Gamma_add_one`.
pub fn verify<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    value: &GammaQuotient<K::Element>,
) -> Result<bool, Error> {
    let k = f.constants;
    let mut above = Polynomial::constant(k, value.scale.clone());
    let mut below = Polynomial::constant(k, k.one());
    for (factor, exponent) in &value.factors {
        let side = if *exponent > 0 {
            &mut above
        } else {
            &mut below
        };
        let Ok(size) = u32::try_from(exponent.unsigned_abs()) else {
            return Ok(false);
        };
        *side = polynomial::multiply(k, side, &polynomial::power(k, factor, size)?)?;
    }
    // Multiplied out instead of reduced, so that no gcd is trusted.
    Ok(polynomial::multiply(k, &above, &a.denominator)?
        == polynomial::multiply(k, &below, &a.numerator)?)
}

/// `lim Π_{j=from}^{n-1} a(j)` for `n → ∞`.
pub fn infinite_product<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    poles: &[i64],
    from: i64,
) -> Result<InfiniteProduct<K::Element>, Error> {
    let k = f.constants;
    let run = k.ctx().run();
    let finite = finite_product(f, a, poles, from)?;
    if let Some(index) = finite.undefined_at {
        return Ok(InfiniteProduct::Undefined { index });
    }
    if finite.zero_at.is_some() {
        return Ok(InfiniteProduct::Zero);
    }
    if !verify(f, a, &finite.value)? {
        return Err(crate::internal("a product fails its check"));
    }
    // The partial products behave like C (n!)^d cⁿ n^A, C ≠ 0.
    let found = leading(f, a)?;
    let (Some(scale), Some(power)) = (
        k.rational_value(&found.scale),
        k.rational_value(&found.next),
    ) else {
        return Ok(if found.degree < 0 {
            InfiniteProduct::Zero
        } else {
            InfiniteProduct::Undecided
        });
    };
    let size = scale.abs().subtract(&Rational::ONE, run)?.signum();
    let growth = [found.degree.signum() as i32, size, power.signum()]
        .into_iter()
        .find(|part| *part != 0)
        .unwrap_or(0);
    Ok(match growth {
        -1 => InfiniteProduct::Zero,
        1 => InfiniteProduct::Infinite {
            sign: if scale.signum() < 0 {
                0
            } else {
                match eventual_sign(f, a, from)? {
                    Some(sign) => sign,
                    None => return Ok(InfiniteProduct::Undecided),
                }
            },
        },
        _ if scale.signum() < 0 => InfiniteProduct::Alternating(finite.value),
        _ => InfiniteProduct::Value(finite.value),
    })
}

/// The most factors whose sign is taken one by one.
const SIGNS: i64 = 1 << 12;

/// The sign of `Π_{j=from}^{n-1} a(j)` for large `n`, with rational
/// coefficients and a positive leading coefficient: past a bound for the
/// roots every factor is positive.
fn eventual_sign<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
    from: i64,
) -> Result<Option<i32>, Error> {
    let k = f.constants;
    let run = k.ctx().run();
    let Some(bound) = root_bound(f, a)? else {
        return Ok(None);
    };
    let steps = bound.subtract(&Rational::from_integer(Integer::from_i64(from)), run)?;
    if steps > Rational::from_integer(Integer::from_i64(SIGNS)) {
        return Ok(None);
    }
    let mut sign = 1;
    let mut at = from;
    while Rational::from_integer(Integer::from_i64(at)) <= bound {
        k.check()?;
        let value = crate::sequence::value_at(f, a, at)?;
        let Some(value) = k.rational_value(&value) else {
            return Ok(None);
        };
        sign *= value.signum();
        at += 1;
    }
    Ok(Some(sign))
}

/// A number above the magnitude of every zero and pole, for rational
/// coefficients; zero has none.
pub fn root_bound<K: ConstantField>(
    f: &FunctionField<'_, K>,
    a: &Fraction<K::Element>,
) -> Result<Option<Rational>, Error> {
    let k = f.constants;
    let run = k.ctx().run();
    if a.numerator.is_zero() {
        return Ok(None);
    }
    // Cauchy's bound: the roots of a monic polynomial have magnitudes
    // below one more than that of its largest coefficient.
    let mut bound = Rational::ONE;
    for part in [&a.numerator, &a.denominator] {
        for c in polynomial::monic(k, part)?.coefficients() {
            let Some(c) = k.rational_value(c) else {
                return Ok(None);
            };
            let c = c.abs().add(&Rational::ONE, run)?;
            if c > bound {
                bound = c;
            }
        }
    }
    Ok(Some(bound))
}
