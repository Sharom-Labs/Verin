use std::fmt;

use verin_arithmetic::ArithmeticError;
use verin_execution::Interrupt;

/// Why a polynomial operation gave no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PolynomialError {
    /// The divisor was the zero polynomial.
    DivisionByZero,
    /// The divisor does not divide exactly (exact division), or a quotient
    /// coefficient is not in the coefficient ring (division with remainder
    /// over the integers by a divisor whose leading coefficient is not ±1).
    NotDivisible,
    /// A leading coefficient has no inverse modulo a composite modulus.
    NotInvertible,
    /// The operands have different moduli.
    DifferentModuli,
    /// The operands have different numbers of variables or monomial orders.
    DifferentRings,
    /// A monomial exponent left the `u32` range.
    ExponentOverflow,
    /// A root search could not decide (a split line stayed degenerate after
    /// every perturbation, or two real parts could not be told apart or
    /// proved equal within the refinement limit). Never a wrong answer.
    Undecided,
    /// The run stopped the computation; see [`Interrupt`].
    Interrupted(Interrupt),
}

impl From<Interrupt> for PolynomialError {
    fn from(interrupt: Interrupt) -> PolynomialError {
        PolynomialError::Interrupted(interrupt)
    }
}

impl From<ArithmeticError> for PolynomialError {
    // Not named `error`: in the Lean translation that would shadow the
    // module's namespace.
    fn from(arithmetic_error: ArithmeticError) -> PolynomialError {
        match arithmetic_error {
            ArithmeticError::Interrupted(interrupt) => PolynomialError::Interrupted(interrupt),
            // Polynomial code divides coefficients only by nonzero values;
            // anything else reaching here is a division by zero.
            _ => PolynomialError::DivisionByZero,
        }
    }
}

impl fmt::Display for PolynomialError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PolynomialError::DivisionByZero => write!(f, "division by the zero polynomial"),
            PolynomialError::NotDivisible => write!(f, "the divisor does not divide exactly"),
            PolynomialError::NotInvertible => {
                write!(
                    f,
                    "the leading coefficient is not invertible modulo the modulus"
                )
            }
            PolynomialError::DifferentModuli => {
                write!(f, "the polynomials have different moduli")
            }
            PolynomialError::DifferentRings => write!(
                f,
                "the polynomials have different variables or monomial orders"
            ),
            PolynomialError::ExponentOverflow => write!(f, "an exponent exceeds 2^32 - 1"),
            PolynomialError::Undecided => write!(
                f,
                "the polynomial computation could not decide within its resource bounds"
            ),
            PolynomialError::Interrupted(interrupt) => write!(f, "{interrupt}"),
        }
    }
}

impl std::error::Error for PolynomialError {}
