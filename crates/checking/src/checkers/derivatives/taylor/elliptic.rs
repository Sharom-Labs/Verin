//! Jets of the incomplete elliptic integrals in the amplitude, for a
//! constant parameter and characteristic.
//!
//! `F`, `E`, and `Π` are integrals from 0 to the amplitude `φ`, so for real
//! `-π/2 < φ < π/2` with `1 - m sin²φ > 0` and `1 - n sin²φ > 0` they are
//! analytic at `φ` with the derivative
//!
//! | Function | Derivative |
//! |---|---|
//! | `F(φ|m)` | `(1 - m sin²φ)^(-1/2)` |
//! | `E(φ|m)` | `(1 - m sin²φ)^(1/2)` |
//! | `Π(n; φ|m)` | `(1 - n sin²φ)^-1 (1 - m sin²φ)^(-1/2)` |
//!
//! Elsewhere the jet is unknown, which says nothing.

use std::cmp::Ordering;

use verin_kernel::{Ctx, Error, Expr, FunctionId};

use super::named::real;
use super::{Jet, Taylor, number, rational};
use crate::checkers::compare::sign;
use crate::checkers::evaluate::{Evaluation, Evaluator};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    First,
    Second,
    Third,
}

impl Kind {
    /// The kind of an incomplete integral; the complete ones have no
    /// amplitude.
    pub(super) fn of(ctx: &Ctx<'_>, function: FunctionId, arguments: &[Expr]) -> Option<Kind> {
        let descriptor = ctx.registry().function_descriptor(function)?;
        match (&*descriptor.name, arguments.len()) {
            ("elliptic_integral_first_kind", 2) => Some(Kind::First),
            ("elliptic_integral_second_kind", 2) => Some(Kind::Second),
            ("elliptic_integral_third_kind", 3) => Some(Kind::Third),
            _ => None,
        }
    }
}

/// Whether a value is real and positive for certain.
fn positive(value: &Evaluation) -> bool {
    real(value) == Some(true)
        && match value {
            Evaluation::Value(exact) => exact.real.signum() > 0,
            Evaluation::Approximate(boxed) => sign(&boxed.real) == Some(Ordering::Greater),
            _ => false,
        }
}

impl Taylor {
    /// The jet of `function(φ, constants)`, the constants being `m`, or `n`
    /// and `m`.
    pub(super) fn elliptic(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        function: FunctionId,
        kind: Kind,
        amplitude: &Jet,
        constants: &[Evaluation],
    ) -> Result<Jet, Error> {
        let first = &amplitude[0];
        for value in std::iter::once(first).chain(constants) {
            if matches!(value, Evaluation::Undecided) {
                return Ok(self.filled(Evaluation::Undecided));
            }
        }
        // A little less than π/2.
        for direction in [1, -1] {
            let distance = Self::product(evaluator, &[number(direction), first.clone()])?;
            let bound = rational(evaluator, 15_707, 10_000)?;
            if !positive(&Self::sum(evaluator, &[bound, distance])?) {
                return Ok(self.filled(Evaluation::Unknown));
            }
        }
        let sine = self.sine_cosine(evaluator, amplitude)?.0;
        let square = self.multiply(evaluator, &sine, &sine)?;
        let mut factors = Vec::with_capacity(constants.len());
        for constant in constants {
            let minus = Self::product(evaluator, &[number(-1), constant.clone()])?;
            let product = self.multiply(evaluator, &self.constant(minus), &square)?;
            let factor = self.shift(evaluator, &product, 1)?;
            if !positive(&factor[0]) {
                return Ok(self.filled(Evaluation::Unknown));
            }
            factors.push(factor);
        }
        let Some(radicand) = factors.pop() else {
            return Ok(self.filled(Evaluation::Unknown));
        };
        let exponent = if kind == Kind::Second { 1 } else { -1 };
        let exponent = self.constant(rational(evaluator, exponent, 2)?);
        let mut slope = self.power(evaluator, &radicand, &exponent, false)?;
        for factor in &factors {
            let reciprocal = self.reciprocal(evaluator, factor)?;
            slope = self.multiply(evaluator, &slope, &reciprocal)?;
        }
        let mut values = vec![first.clone()];
        values.extend_from_slice(constants);
        let value = evaluator.apply(function, &values)?;
        let rate = self.rate(evaluator, amplitude)?;
        let rate = self.multiply(evaluator, &slope, &rate)?;
        self.integrate(evaluator, value, &rate)
    }
}
