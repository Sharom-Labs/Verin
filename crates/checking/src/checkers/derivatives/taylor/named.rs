//! Jets of the named elementary functions (registered by name, not
//! built-ins).
//!
//! The inverse functions and `arctan_xy` are integrated from their
//! derivatives: with `f′(u) = g(u)`, `f(a + t) = f(u₀) + ∫ g(u)·u′`, so
//! `f_k = (g·u′)_(k-1) / k`, with `g` from existing jet operations
//! (powers, reciprocals) and only `f_0` from the function's enclosure:
//!
//! | `f` | `g` |
//! |---|---|
//! | `arcsin` | `(1 - u²)^(-1/2)` |
//! | `arccos` | `-(1 - u²)^(-1/2)` |
//! | `arctan` | `(1 + u²)^-1` |
//! | `arsinh` | `(1 + u²)^(-1/2)` |
//! | `arcosh` | `(u + 1)^(-1/2) · (u - 1)^(-1/2)` |
//! | `artanh` | `(1 - u²)^-1` |
//! | `arctan(x=x, y=y)` | `(x y′ - y x′) / (x² + y²)` (the whole rate) |
//!
//! Each `g` is undefined exactly where `f` is undefined or not
//! differentiable off its cuts (`arcsin` at `±1`, `arctan` at `±i`), so
//! those points are skipped. On a cut the jet is undefined beyond its value
//! unless the path cannot leave the cut (see [`super::cuts`]); the cut is
//! where `1 - u²` (`arcsin`, `arccos`, `artanh`), `1 + u²` (`arctan`,
//! `arsinh`), or `u - 1` (`arcosh`) lies on `(-∞, 0]`, and `y = 0, x ≤ 0`
//! for `arctan_xy`. `arctan_xy` is defined for real arguments only: a jet with
//! a non-real coefficient is undefined (not differentiable) beyond its
//! value.
//!
//! The hyperbolic functions come from `exp`: `sinh = (e^u - e^-u)/2`,
//! `cosh = (e^u + e^-u)/2`, `tanh = (e^u - e^-u)/(e^u + e^-u)`, so they need
//! no enclosure of their own and check the claims' `sinh`, `cosh`, and
//! `tanh` values (evaluated through those enclosures) independently.

use verin_kernel::{Ctx, Error, FunctionId};

use super::{Jet, Taylor, number, rational};
use crate::checkers::evaluate::{Evaluation, Evaluator};

/// A named elementary function with a jet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Named {
    Arcsin,
    Arccos,
    Arctan,
    ArctanXY,
    Sinh,
    Cosh,
    Tanh,
    Arsinh,
    Arcosh,
    Artanh,
}

const NAMES: [(&str, Named); 10] = [
    ("arcsin", Named::Arcsin),
    ("arccos", Named::Arccos),
    ("arctan", Named::Arctan),
    ("arctan_xy", Named::ArctanXY),
    ("sinh", Named::Sinh),
    ("cosh", Named::Cosh),
    ("tanh", Named::Tanh),
    ("arsinh", Named::Arsinh),
    ("arcosh", Named::Arcosh),
    ("artanh", Named::Artanh),
];

/// Which functions met so far are named ones: each function's descriptor
/// is read once per jet computation.
#[derive(Default)]
pub(super) struct NamedFunctions {
    known: Vec<(FunctionId, Option<Named>)>,
}

impl NamedFunctions {
    pub(super) fn of(&mut self, ctx: &Ctx<'_>, function: FunctionId) -> Option<Named> {
        if let Some(&(_, named)) = self.known.iter().find(|(id, _)| *id == function) {
            return named;
        }
        let named = ctx
            .registry()
            .function_descriptor(function)
            .filter(|descriptor| descriptor.decorations.is_empty())
            .and_then(|descriptor| {
                NAMES
                    .iter()
                    .find(|(name, _)| *name == descriptor.name)
                    .map(|&(_, named)| named)
            });
        self.known.push((function, named));
        named
    }
}

/// Whether a value is real: `None` when its box cannot tell, or when it is
/// not a value.
pub(super) fn real(value: &Evaluation) -> Option<bool> {
    match value {
        Evaluation::Value(exact) => Some(exact.is_real()),
        Evaluation::Approximate(boxed) if boxed.is_real() => Some(true),
        Evaluation::Approximate(boxed) if !boxed.imaginary.contains_zero() => Some(false),
        _ => None,
    }
}

impl Taylor {
    /// The jet of `function(arguments)` (`second` is used by `arctan_xy`
    /// only); with `cut`, undefined beyond the value on the function's cut.
    pub(super) fn named(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        function: FunctionId,
        named: Named,
        first: &Jet,
        second: &Jet,
        cut: bool,
    ) -> Result<Jet, Error> {
        let u = first;
        let minus_half = self.constant(rational(evaluator, -1, 2)?);
        if cut
            && let Some(w) = self.cut_value(evaluator, named, &u[0])?
            && let Some(filler) = Self::cut_filler(&w)
        {
            let value = evaluator.apply(function, std::slice::from_ref(&u[0]))?;
            return Ok(self.after(value, filler));
        }
        let g = match named {
            Named::Sinh | Named::Cosh | Named::Tanh => return self.hyperbolic(evaluator, named, u),
            Named::ArctanXY => return self.arctan_xy(evaluator, function, second, first, cut),
            Named::Arcsin => {
                let base = self.one_plus_square(evaluator, u, -1)?;
                self.power(evaluator, &base, &minus_half, false)?
            }
            Named::Arccos => {
                let base = self.one_plus_square(evaluator, u, -1)?;
                let root = self.power(evaluator, &base, &minus_half, false)?;
                self.scale(evaluator, &root, number(-1))?
            }
            Named::Arctan => {
                let base = self.one_plus_square(evaluator, u, 1)?;
                self.reciprocal(evaluator, &base)?
            }
            Named::Arsinh => {
                let base = self.one_plus_square(evaluator, u, 1)?;
                self.power(evaluator, &base, &minus_half, false)?
            }
            Named::Arcosh => {
                let above = self.shift(evaluator, u, 1)?;
                let below = self.shift(evaluator, u, -1)?;
                let above = self.power(evaluator, &above, &minus_half, false)?;
                let below = self.power(evaluator, &below, &minus_half, false)?;
                self.multiply(evaluator, &above, &below)?
            }
            Named::Artanh => {
                let base = self.one_plus_square(evaluator, u, -1)?;
                self.reciprocal(evaluator, &base)?
            }
        };
        let value = evaluator.apply(function, std::slice::from_ref(&u[0]))?;
        let derivative = self.rate(evaluator, u)?;
        let rate = self.multiply(evaluator, &g, &derivative)?;
        self.integrate(evaluator, value, &rate)
    }

    /// The value whose membership in `(-∞, 0]` marks the cut of an inverse
    /// function at `u`: `1 - u²` (`arcsin`, `arccos`, `artanh`), `1 + u²`
    /// (`arctan`, `arsinh`), `u - 1` (`arcosh`).
    fn cut_value(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        named: Named,
        u: &Evaluation,
    ) -> Result<Option<Evaluation>, Error> {
        let (sign, shift) = match named {
            Named::Arcsin | Named::Arccos | Named::Artanh => (-1, 1),
            Named::Arctan | Named::Arsinh => (1, 1),
            Named::Arcosh => return Ok(Some(Self::sum(evaluator, &[u.clone(), number(-1)])?)),
            Named::ArctanXY | Named::Sinh | Named::Cosh | Named::Tanh => return Ok(None),
        };
        let square = Self::product(evaluator, &[number(sign), u.clone(), u.clone()])?;
        Ok(Some(Self::sum(evaluator, &[number(shift), square])?))
    }

    /// `arctan(x=x, y=y)`: the value from the enclosure, the rest integrated
    /// from `(x y′ - y x′) / (x² + y²)`; with `cut`, undefined beyond the
    /// value on the cut `y = 0, x ≤ 0`.
    fn arctan_xy(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        function: FunctionId,
        y: &Jet,
        x: &Jet,
        cut: bool,
    ) -> Result<Jet, Error> {
        let mut realness = Some(true);
        for (k, coefficient) in y.iter().zip(x).flat_map(|(a, b)| [a, b]).enumerate() {
            match real(coefficient) {
                Some(true) => {}
                // Not real at the point: undefined there.
                Some(false) if k < 2 => return Ok(self.filled(Evaluation::Undefined)),
                // Real at the point but not along the line: undefined
                // nearby, so not differentiable.
                Some(false) => realness = realness.and(Some(false)),
                None if coefficient.is_value() => {
                    return Ok(self.filled(Evaluation::Undecided));
                }
                // Undefined or unknown coefficients pass along.
                None => {}
            }
        }
        let value = evaluator.apply(function, &[x[0].clone(), y[0].clone()])?;
        if realness == Some(false) {
            let mut jet = self.filled(Evaluation::Undefined);
            jet[0] = value;
            return Ok(jet);
        }
        if cut && let Some(on) = self.on_point_angle_cut(&value, &y[0], &x[0]) {
            return Ok(on);
        }
        let (y_rate, x_rate) = (self.rate(evaluator, y)?, self.rate(evaluator, x)?);
        let along_y = self.multiply(evaluator, x, &y_rate)?;
        let along_x = self.multiply(evaluator, y, &x_rate)?;
        let along_x = self.scale(evaluator, &along_x, number(-1))?;
        let numerator = self.add(evaluator, &along_y, &along_x)?;
        let x_squared = self.multiply(evaluator, x, x)?;
        let y_squared = self.multiply(evaluator, y, y)?;
        let denominator = self.add(evaluator, &x_squared, &y_squared)?;
        let denominator = self.reciprocal(evaluator, &denominator)?;
        let rate = self.multiply(evaluator, &numerator, &denominator)?;
        self.integrate(evaluator, value, &rate)
    }

    /// `sinh`, `cosh`, or `tanh` of `u` from `e^u` and `e^-u`.
    fn hyperbolic(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        named: Named,
        u: &Jet,
    ) -> Result<Jet, Error> {
        let growing = self.exp(evaluator, u)?;
        let negated = self.scale(evaluator, u, number(-1))?;
        let decaying = self.exp(evaluator, &negated)?;
        let decaying_negated = self.scale(evaluator, &decaying, number(-1))?;
        let difference = self.add(evaluator, &growing, &decaying_negated)?;
        let sum = self.add(evaluator, &growing, &decaying)?;
        let half = rational(evaluator, 1, 2)?;
        match named {
            Named::Sinh => self.scale(evaluator, &difference, half),
            Named::Cosh => self.scale(evaluator, &sum, half),
            _ => {
                let reciprocal = self.reciprocal(evaluator, &sum)?;
                self.multiply(evaluator, &difference, &reciprocal)
            }
        }
    }

    /// `1 + sign·u²`.
    fn one_plus_square(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        u: &Jet,
        sign: i64,
    ) -> Result<Jet, Error> {
        let square = self.multiply(evaluator, u, u)?;
        let signed = self.scale(evaluator, &square, number(sign))?;
        self.shift(evaluator, &signed, 1)
    }

    /// `u + c`.
    pub(super) fn shift(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        u: &Jet,
        c: i64,
    ) -> Result<Jet, Error> {
        let mut jet = u.clone();
        jet[0] = Self::sum(evaluator, &[u[0].clone(), number(c)])?;
        Ok(jet)
    }

    /// `c·u`.
    fn scale(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        u: &Jet,
        c: Evaluation,
    ) -> Result<Jet, Error> {
        let mut jet = Vec::with_capacity(u.len());
        for coefficient in u {
            jet.push(Self::product(evaluator, &[c.clone(), coefficient.clone()])?);
        }
        Ok(jet)
    }

    /// The jet of `du/dt`, to one order less (the last coefficient, never
    /// read by a truncated product, is zero).
    pub(super) fn rate(&self, evaluator: &mut Evaluator<'_, '_>, u: &Jet) -> Result<Jet, Error> {
        let mut jet = Vec::with_capacity(self.order + 1);
        for k in 0..self.order {
            let weight = number(k as i64 + 1);
            jet.push(Self::product(evaluator, &[weight, u[k + 1].clone()])?);
        }
        jet.push(number(0));
        Ok(jet)
    }

    /// `f` with `f_0 = value` and `f′ = rate`: `f_k = rate_(k-1) / k`.
    pub(super) fn integrate(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        value: Evaluation,
        rate: &Jet,
    ) -> Result<Jet, Error> {
        let mut jet = Vec::with_capacity(self.order + 1);
        jet.push(value);
        for k in 1..=self.order {
            let weight = rational(evaluator, 1, k)?;
            jet.push(Self::product(evaluator, &[weight, rate[k - 1].clone()])?);
        }
        Ok(jet)
    }
}
