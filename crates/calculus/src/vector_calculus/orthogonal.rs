//! Differential operators on orthogonal charts. Components are in the
//! orthonormal basis; derivatives are taken with respect to chart axes.

use super::{Definedness, Operator, coordinates, derivative, strip};
use verin_kernel::{BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, Integer};

pub(super) struct Metric<'a, 'w> {
    ctx: &'a Ctx<'w>,
    chart: &'a coordinates::Chart<'w>,
    factors: Vec<Expr>,
    volume: Expr,
    minus_one: Expr,
    domain: &'a mut Definedness,
}

impl<'a, 'w> Metric<'a, 'w> {
    pub(super) fn new(
        ctx: &'a Ctx<'w>,
        chart: &'a coordinates::Chart<'w>,
        domain: &'a mut Definedness,
    ) -> Result<Self, Error> {
        let factors = chart.factors(ctx)?;
        let volume = ctx.construct_builtin(F::Multiply, &factors)?;
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        Ok(Self {
            ctx,
            chart,
            factors,
            volume,
            minus_one,
            domain,
        })
    }

    fn d(&mut self, value: Expr, axis: usize) -> Result<Expr, Error> {
        self.ctx.check()?;
        let (value, _) = derivative(self.ctx, value, self.chart.axes[axis], 1)?;
        strip(self.ctx, self.domain, value)
    }

    fn divide(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        ctx.multiply(a, ctx.power(b, self.minus_one)?)
    }

    fn subtract(&self, a: Expr, b: Expr) -> Result<Expr, Error> {
        self.ctx.add(a, self.ctx.multiply(self.minus_one, b)?)
    }

    fn gradient(&mut self, value: Expr) -> Result<Vec<Expr>, Error> {
        (0..self.factors.len())
            .map(|i| {
                let derivative = self.d(value, i)?;
                self.divide(derivative, self.factors[i])
            })
            .collect()
    }

    fn divergence(&mut self, values: &[Expr]) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let mut numerator = Vec::with_capacity(values.len());
        for (i, &value) in values.iter().enumerate() {
            let mut terms = self.factors.clone();
            terms[i] = value;
            numerator.push(self.d(ctx.construct_builtin(F::Multiply, &terms)?, i)?);
        }
        self.divide(ctx.construct_builtin(F::Add, &numerator)?, self.volume)
    }

    fn curl(&mut self, values: &[Expr]) -> Result<Vec<Expr>, Error> {
        let ctx = self.ctx;
        let mut minor = |i: usize, j: usize| {
            let a = self.d(ctx.multiply(self.factors[j], values[j])?, i)?;
            let b = self.d(ctx.multiply(self.factors[i], values[i])?, j)?;
            self.divide(
                self.subtract(a, b)?,
                ctx.multiply(self.factors[i], self.factors[j])?,
            )
        };
        match values.len() {
            2 => Ok(vec![minor(0, 1)?]),
            3 => Ok(vec![minor(1, 2)?, minor(2, 0)?, minor(0, 1)?]),
            _ => Err(Error::new(
                ErrorKind::ShapeMismatch,
                "curl needs a 2D or 3D field",
            )),
        }
    }

    fn vector_laplacian(&mut self, values: &[Expr]) -> Result<Vec<Expr>, Error> {
        let div = self.divergence(values)?;
        let grad_div = self.gradient(div)?;
        let curl = self.curl(values)?;
        let curl_curl = if values.len() == 2 {
            // Regard the scalar curl as the z component of a 3D field
            // independent of z, then take its in-plane curl.
            let derivatives = self.gradient(curl[0])?;
            vec![
                derivatives[1],
                self.ctx.multiply(self.minus_one, derivatives[0])?,
            ]
        } else {
            self.curl(&curl)?
        };
        grad_div
            .into_iter()
            .zip(curl_curl)
            .map(|(a, b)| self.subtract(a, b))
            .collect()
    }

    // Differentiate the ambient gradient, then project back onto the
    // orthonormal chart basis. This includes the derivatives of the basis
    // vectors (the polar radial Hessian is not merely second partials).
    pub(super) fn hessian(&mut self, partials: &[Expr], packed: bool) -> Result<Vec<Expr>, Error> {
        let ctx = self.ctx;
        let basis = self.chart.basis(ctx, &self.chart.axes)?;
        let gradient = partials
            .iter()
            .zip(&self.factors)
            .map(|(&derivative, &scale)| self.divide(derivative, scale))
            .collect::<Result<Vec<_>, _>>()?;
        let n = basis.len();
        let dot = |a: &[Expr], b: &[Expr]| {
            let terms = a
                .iter()
                .zip(b)
                .map(|(&x, &y)| ctx.multiply(x, y))
                .collect::<Result<Vec<_>, _>>()?;
            ctx.construct_builtin(F::Add, &terms)
        };
        let mut ambient = Vec::with_capacity(n);
        for i in 0..n {
            ambient.push(dot(
                &basis.iter().map(|a| a[i]).collect::<Vec<_>>(),
                &gradient,
            )?);
        }
        let size = if packed { n * (n + 1) / 2 } else { n * n };
        let mut out = vec![ctx.integer(Integer::ZERO)?; size];
        for j in 0..n {
            let derivative = ambient
                .iter()
                .map(|&x| self.d(x, j))
                .collect::<Result<Vec<_>, _>>()?;
            let start = if packed { j } else { 0 };
            for (i, axis) in basis.iter().enumerate().skip(start) {
                let index = if packed {
                    i * (i + 1) / 2 + j
                } else {
                    i * n + j
                };
                out[index] = self.divide(dot(&derivative, axis)?, self.factors[j])?;
            }
        }
        Ok(out)
    }

    pub(super) fn evaluate(
        &mut self,
        op: Operator,
        values: &[Expr],
        scalar: bool,
    ) -> Result<Vec<Expr>, Error> {
        match op {
            Operator::Gradient => self.gradient(values[0]),
            Operator::Divergence => Ok(vec![self.divergence(values)?]),
            Operator::Curl => self.curl(values),
            Operator::Laplacian if scalar => {
                let gradient = self.gradient(values[0])?;
                Ok(vec![self.divergence(&gradient)?])
            }
            Operator::Laplacian => self.vector_laplacian(values),
        }
    }
}
