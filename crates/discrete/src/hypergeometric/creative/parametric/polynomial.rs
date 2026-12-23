//! Bounded reader for the rational polynomial language used in certificates.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, NodeView, Rational};
use verin_polynomials::Monomial;

use crate::{int, rational};

use super::super::{ORDER, Poly, add, integer, mul, polynomial_error};

pub(super) struct Ring<'a, 'w> {
    ctx: &'a Ctx<'w>,
    variables: &'a [Expr],
}

impl<'a, 'w> Ring<'a, 'w> {
    pub(super) fn new(ctx: &'a Ctx<'w>, variables: &'a [Expr]) -> Self {
        Self { ctx, variables }
    }

    fn term(&self, power: Option<(usize, u32)>, coefficient: Rational) -> Result<Poly, Error> {
        let mut exponents = vec![0; self.variables.len()];
        if let Some((at, degree)) = power {
            exponents[at] = degree;
        }
        Poly::new(
            self.variables.len(),
            ORDER,
            vec![(Monomial::from_slice(&exponents), coefficient)],
            self.ctx.run(),
        )
        .map_err(polynomial_error)
    }

    pub(super) fn read<const N: usize>(
        &self,
        expressions: [Expr; N],
    ) -> Result<Option<[Poly; N]>, Error> {
        let mut out = Vec::with_capacity(N);
        for e in expressions {
            let Some(p) = self.one(e, &mut 250)? else {
                return Ok(None);
            };
            out.push(p);
        }
        Ok(out.try_into().ok())
    }

    fn one(&self, e: Expr, fuel: &mut usize) -> Result<Option<Poly>, Error> {
        if *fuel == 0 {
            return Ok(None);
        }
        *fuel -= 1;
        if let Some(i) = self.variables.iter().position(|&v| v == e) {
            return self.term(Some((i, 1)), Rational::ONE).map(Some);
        }
        if let Some(q) = rational(self.ctx, e)? {
            return self.term(None, q).map(Some);
        }
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(e)?
        else {
            return Ok(None);
        };
        if function == B::Add.id() || function == B::Multiply.id() {
            let product = function == B::Multiply.id();
            let mut p = self.term(None, integer(i64::from(product)))?;
            for &arg in arguments {
                let Some(q) = self.one(arg, fuel)? else {
                    return Ok(None);
                };
                if product && p.total_degree().unwrap_or(0) + q.total_degree().unwrap_or(0) > 12 {
                    return Ok(None);
                }
                p = if product {
                    mul(self.ctx, &p, &q)?
                } else {
                    add(self.ctx, &p, &q)?
                };
            }
            return Ok(Some(p));
        }
        if function == B::Power.id()
            && let &[base, d] = arguments
            && let Some(at) = self.variables.iter().position(|&v| v == base)
            && let NodeView::Integer(d) = self.ctx.view(d)?
            && let Some(d) = d.to_i64().filter(|d| (1..=8).contains(d))
        {
            return self.term(Some((at, d as u32)), Rational::ONE).map(Some);
        }
        Ok(None)
    }
}

pub(super) fn render(ctx: &Ctx<'_>, p: &Poly, variables: &[Expr]) -> Result<Expr, Error> {
    let mut sum = int(ctx, 0)?;
    for (m, c) in p.terms() {
        let mut term = ctx.rational(c.clone())?;
        for (&e, &v) in m.exponents().iter().zip(variables) {
            if e != 0 {
                term = ctx.multiply(term, ctx.power(v, int(ctx, i64::from(e))?)?)?;
            }
        }
        sum = ctx.add(sum, term)?;
    }
    Ok(sum)
}
