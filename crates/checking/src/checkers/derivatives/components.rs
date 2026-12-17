//! Jets of the complex-component functions along a real variable: with
//! `t` real, the coefficients of `conjugate(u(a + t))`, `real_part`, and
//! `imaginary_part` are those of `u` conjugated, or their real or
//! imaginary parts; `abs u` is `(u·conjugate u)^(1/2)`, `sign u` is
//! `u·(u·conjugate u)^(-1/2)`, and `phase u` is `imaginary_part(log u)`
//! (undefined beyond its value on the cut of `log`, unless `u` is real).
//! Along a complex variable none of them is differentiable (unless
//! constant), so their jets are unknown there and the point is skipped.

use cedar_arithmetic::{Ball, Dyadic, Integer, Rational};
use cedar_kernel::{BuiltinFunction, Ctx, Error, FunctionId};

use super::taylor::{Jet, Taylor};
use crate::checkers::boxes::ComplexBox;
use crate::checkers::evaluate::{Evaluation, Evaluator};
use crate::checkers::gaussian::Gaussian;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Component {
    Magnitude,
    Sign,
    Conjugate,
    RealPart,
    ImaginaryPart,
    Phase,
}

impl Component {
    pub(crate) fn of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Component> {
        if function == BuiltinFunction::Magnitude.id() {
            return Some(Component::Magnitude);
        }
        let descriptor = ctx.registry().function_descriptor(function)?;
        if !descriptor.decorations.is_empty() {
            return None;
        }
        Some(match descriptor.name.as_str() {
            "sign" => Component::Sign,
            "conjugate" => Component::Conjugate,
            "real_part" => Component::RealPart,
            "imaginary_part" => Component::ImaginaryPart,
            "phase" => Component::Phase,
            _ => return None,
        })
    }
}

/// Which part of a coefficient to keep.
#[derive(Clone, Copy)]
enum Map {
    Conjugate,
    Real,
    Imaginary,
}

fn zero_ball() -> Ball {
    Ball::from_dyadic(Dyadic::ZERO)
}

fn map(value: &Evaluation, how: Map) -> Evaluation {
    match value {
        Evaluation::Value(exact) => {
            let zero = Rational::from_integer(Integer::ZERO);
            Evaluation::Value(match how {
                Map::Conjugate => Gaussian {
                    real: exact.real.clone(),
                    imaginary: exact.imaginary.negate(),
                },
                Map::Real => Gaussian::real(exact.real.clone()),
                Map::Imaginary => Gaussian {
                    real: exact.imaginary.clone(),
                    imaginary: zero,
                },
            })
        }
        Evaluation::Approximate(boxed) => Evaluation::Approximate(Box::new(match how {
            Map::Conjugate => ComplexBox {
                real: boxed.real.clone(),
                imaginary: boxed.imaginary.negate(),
            },
            Map::Real => ComplexBox::real(boxed.real.clone()),
            Map::Imaginary => ComplexBox {
                real: boxed.imaginary.clone(),
                imaginary: zero_ball(),
            },
        })),
        other => other.clone(),
    }
}

fn each(jet: &Jet, how: Map) -> Jet {
    jet.iter().map(|value| map(value, how)).collect()
}

/// `sign/2`.
fn half(evaluator: &Evaluator<'_, '_>, sign: i64) -> Result<Evaluation, Error> {
    let value = Rational::new(
        Integer::from_i64(sign),
        Integer::from_i64(2),
        evaluator.ctx.run(),
    )?;
    Ok(Evaluation::Value(Gaussian::real(value)))
}

impl Taylor {
    /// The jet of `component(u)` along a real variable.
    pub(crate) fn component(
        &self,
        evaluator: &mut Evaluator<'_, '_>,
        component: Component,
        u: &Jet,
        cut: bool,
    ) -> Result<Jet, Error> {
        match component {
            Component::Conjugate => Ok(each(u, Map::Conjugate)),
            Component::RealPart => Ok(each(u, Map::Real)),
            Component::ImaginaryPart => Ok(each(u, Map::Imaginary)),
            Component::Phase => {
                let logarithm = self.log_jet(evaluator, u, cut)?;
                Ok(each(&logarithm, Map::Imaginary))
            }
            Component::Magnitude | Component::Sign => {
                let square = self.multiply_jets(evaluator, u, &each(u, Map::Conjugate))?;
                let exponent = half(
                    evaluator,
                    if component == Component::Magnitude {
                        1
                    } else {
                        -1
                    },
                )?;
                let power = self.power_jet(evaluator, &square, &self.constant_jet(exponent))?;
                if component == Component::Magnitude {
                    Ok(power)
                } else {
                    self.multiply_jets(evaluator, u, &power)
                }
            }
        }
    }
}
