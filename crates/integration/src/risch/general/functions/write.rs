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
            // The roots are h ± √d.
            Self::ConjugateIntegrals {
                minimal,
                weights,
                monomial: _,
                phase,
            } => {
                let half = k.divide(&minimal.coefficient(k, 1), &k.integer(-2)?)?;
                let half = writing.expression(&half)?;
                let root =
                    b.square_root(writing.expression(&quarter_discriminant(k, minimal)?)?)?;
                let weights = weights
                    .iter()
                    .map(|c| writing.expression(c))
                    .collect::<Result<Vec<_>, _>>()?;
                let phase = writing.expression(phase)?;
                let mut terms = Vec::with_capacity(2);
                for sign in [1, -1] {
                    let tau = b.add(&[half, b.multiply(&[b.integer(sign)?, root])?])?;
                    let argument = b.add(&[phase, b.multiply(&[b.integer(-1)?, tau])?])?;
                    terms.push(b.multiply(&[
                        b.polynomial_at(&weights, tau)?,
                        b.function("exp", tau)?,
                        b.function("exponential_integral", argument)?,
                    ])?);
                }
                b.add(&terms)
            }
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
            // With z = w + d: cos w = cos d cos z + sin d sin z and
            // sin w = cos d sin z − sin d cos z.
            Self::Circular {
                axis: _,
                harmonic: _,
                cosine,
                sine,
                shift,
                kind,
            } => {
                let angle = writing.expression(shift)?;
                let (cos, sin) = (b.function("cos", angle)?, b.function("sin", angle)?);
                let (even, odd) = (writing.expression(cosine)?, writing.expression(sine)?);
                let minus = b.integer(-1)?;
                let first = b.add(&[b.multiply(&[even, cos])?, b.multiply(&[minus, odd, sin])?])?;
                let second = b.add(&[b.multiply(&[even, sin])?, b.multiply(&[odd, cos])?])?;
                let (names, argument, scale, sign) = match kind {
                    Circular::Integral { argument } => (
                        ["cosine_integral", "sine_integral"],
                        writing.expression(argument)?,
                        b.integer(1)?,
                        1,
                    ),
                    // With c = |r|: ∫ cos(r v²) Dv is √(π/(2c)) C(√(2c/π) v),
                    // for C(y) = ∫ cos(π y²/2) Dy, and likewise with S, which
                    // takes the sign of r.
                    Circular::Fresnel { square, root } => {
                        let square = k
                            .as_rational(square)
                            .ok_or_else(|| crate::internal("a Fresnel phase has no sign"))?;
                        let twice = square
                            .abs()
                            .multiply(&Rational::from_integer(Integer::from_i64(2)), k.ctx.run())?;
                        let ratio = b.divide(b.rational(&twice)?, writing.pi()?)?;
                        let size = b.square_root(ratio)?;
                        (
                            ["fresnel_cosine", "fresnel_sine"],
                            b.multiply(&[size, writing.expression(root)?])?,
                            b.divide(b.integer(1)?, size)?,
                            i64::from(square.signum()),
                        )
                    }
                };
                b.multiply(&[
                    scale,
                    b.add(&[
                        b.multiply(&[first, b.function(names[0], argument)?])?,
                        b.multiply(&[b.integer(sign)?, second, b.function(names[1], argument)?])?,
                    ])?,
                ])
            }
        }
    }
}
