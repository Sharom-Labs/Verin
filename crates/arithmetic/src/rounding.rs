//! Rounding directions for correctly rounded results.

/// How a result that is not representable at the target precision is
/// rounded. A correctly rounded result is the exact result rounded once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rounding {
    /// To the nearest representable value; ties go to the one with an even
    /// last bit. The default.
    Nearest,
    /// Toward zero (truncation).
    TowardZero,
    /// Toward positive infinity (ceiling).
    TowardPositiveInfinity,
    /// Toward negative infinity (floor).
    TowardNegativeInfinity,
}
