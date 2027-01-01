//! Terms as expressions.
use super::*;
use crate::build::Expressible;

/// What a term needs of the writer of the whole answer.
pub(in crate::risch::general) struct Writing<'a, 'b, 'c, 'd, 'w> {
    pub(in crate::risch::general) k: &'a K<'b, 'w>,
    pub(in crate::risch::general) builder: &'a Builder<'c, 'd>,
    /// An element in the variables that the builder names.
    pub(in crate::risch::general) element: &'a dyn Fn(&F) -> Result<F, Error>,
}

impl Writing<'_, '_, '_, '_, '_> {
    fn expression(&self, f: &F) -> Result<Expr, Error> {
        self.k.expression(self.builder, &(self.element)(f)?)
    }

    fn exponential(&self, f: &F) -> Result<Expr, Error> {
        self.builder.function("exp", self.expression(f)?)
    }

    fn pi(&self) -> Result<Expr, Error> {
        let ctx = self.builder.ctx;
        let pi = ctx
            .registry()
            .function("pi")
            .ok_or_else(|| crate::internal("π is not registered"))?;
        ctx.construct(pi, &[])
    }

    fn polylogarithm(&self, order: i64, argument: Expr) -> Result<Expr, Error> {
        let b = self.builder;
        if order == 1 {
            let difference = b.add(&[b.integer(1)?, b.multiply(&[b.integer(-1)?, argument])?])?;
            return b.multiply(&[b.integer(-1)?, b.logarithm(difference, false)?]);
        }
        let function = b
            .ctx
            .registry()
            .function("polylog")
            .ok_or_else(|| crate::internal("the polylogarithm is not registered"))?;
        b.ctx.construct(function, &[argument, b.integer(order)?])
    }
}

impl Term {
    pub(in crate::risch::general) fn write(
        &self,
        writing: &Writing<'_, '_, '_, '_, '_>,
    ) -> Result<Expr, Error> {
        let (k, b) = (writing.k, writing.builder);
        match self {
            Self::ExponentialIntegral {
                coefficient,
                monomial: _,
                argument,
                shift,
            } => b.multiply(&[
                writing.expression(coefficient)?,
                writing.exponential(&k.negate(shift)?)?,
                b.function("exponential_integral", writing.expression(argument)?)?,
            ]),
            // With s² = ∓r, ∫ exp(r v²) Dv = √π/(2 s) erf(s v), or erfi for
            // r > 0. The sign of r is unknown if it has letters; then the
            // formula with erf holds on either branch of the root, because
            // erf is odd.
            Self::ErrorFunction {
                coefficient,
                monomial: _,
                root,
                square,
                shift,
            } => {
                let positive = k.as_rational(square).is_some_and(|r| r.signum() > 0);
                let (name, size) = if positive {
                    ("imaginary_error_function", square.clone())
                } else {
                    ("error_function", k.negate(square)?)
                };
                let scale = b.square_root(writing.expression(&size)?)?;
                let argument = b.multiply(&[scale, writing.expression(root)?])?;
                let half = k.divide(coefficient, &k.integer(2)?)?;
                b.multiply(&[
                    writing.expression(&half)?,
                    writing.exponential(&k.negate(shift)?)?,
                    b.divide(b.square_root(writing.pi()?)?, scale)?,
                    b.function(name, argument)?,
                ])
            }
            Self::Polylogarithms {
                argument, weights, ..
            } => {
                let argument = writing.expression(argument)?;
                let mut terms = Vec::with_capacity(weights.len());
                for (i, weight) in weights.iter().enumerate() {
                    let weight = if i % 2 == 0 {
                        k.negate(weight)?
                    } else {
                        weight.clone()
                    };
                    terms.push(b.multiply(&[
                        writing.expression(&weight)?,
                        writing.polylogarithm(i as i64 + 1, argument)?,
                    ])?);
                }
                b.add(&terms)
            }
            // With L = log(x − b), t L has the derivative t/(x − b) plus
            // Σ m L/(x − a), and
            //   D(L log((x − a)/(b − a)) + Li₂((x − b)/(a − b))) = L/(x − a),
            //   D(L²/2) = L/(x − b).
            // All logarithms are principal: log(1 − w) in the derivative of
            // Li₂(w) is the same logarithm as the one it cancels.
            Self::Dilogarithms {
                axis,
                residue,
                pole,
                factors,
            } => {
                let x = k.parameter(0)?;
                let shifted = k.subtract(&x, pole)?;
                let logarithm = b.logarithm(writing.expression(&shifted)?, false)?;
                let t = writing.expression(&k.parameter(*axis)?)?;
                let mut terms = vec![b.multiply(&[t, logarithm])?];
                for (a, multiplicity) in factors {
                    let value = if a == pole {
                        let square = b.ctx.power(logarithm, b.integer(2)?)?;
                        b.divide(square, b.integer(2)?)?
                    } else {
                        let distance = k.subtract(a, pole)?;
                        let w = k.divide(&shifted, &distance)?;
                        let complement = writing.expression(&k.subtract(&k.one(), &w)?)?;
                        b.add(&[
                            b.multiply(&[logarithm, b.logarithm(complement, false)?])?,
                            writing.polylogarithm(2, writing.expression(&w)?)?,
                        ])?
                    };
                    terms.push(b.multiply(&[b.integer(-multiplicity)?, value])?);
                }
                b.multiply(&[writing.expression(residue)?, b.add(&terms)?])
            }
        }
    }
}
