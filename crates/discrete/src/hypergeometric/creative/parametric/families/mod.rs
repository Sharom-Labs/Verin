//! Decode concrete summand families into a common symbolic shift problem.
//! Bounds and support must be proved before using the zero extension.

mod saalschuetz;
mod vandermonde;
mod weighted;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, StandardDomain};

use crate::{div, int, sub};

use super::{Poly, Spec, polynomial::Ring};

pub(super) fn read(ctx: &Ctx<'_>, body: Expr, lower: Expr, n: Expr) -> Result<Option<Spec>, Error> {
    if lower != int(ctx, 0)? || !natural(ctx, n)? || !matches!(ctx.view(n)?, NodeView::Symbol(_)) {
        return Ok(None);
    }
    let Some(factorial) = ctx.registry().function("factorial") else {
        return Ok(None);
    };
    let NodeView::Lambda { arity: 1, body } = ctx.view(body)? else {
        return Ok(None);
    };
    let fold = Fold {
        ctx,
        factorial,
        n,
        k: ctx.slot(0)?,
        body,
    };
    if let Some(spec) = weighted::read(&fold)? {
        return Ok(Some(spec));
    }
    if let Some(spec) = vandermonde::read(&fold)? {
        return Ok(Some(spec));
    }
    saalschuetz::read(&fold)
}

struct Fold<'a, 'w> {
    ctx: &'a Ctx<'w>,
    factorial: FunctionId,
    n: Expr,
    k: Expr,
    body: Expr,
}

fn natural(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .facts(e)?
        .domain
        .standard
        .contains(StandardDomain::NATURALS))
}

impl Fold<'_, '_> {
    fn fact(&self, x: Expr) -> Result<Expr, Error> {
        self.ctx.construct(self.factorial, &[x])
    }

    fn binomial(&self, n: Expr, k: Expr) -> Result<Expr, Error> {
        let ctx = self.ctx;
        div(
            ctx,
            self.fact(n)?,
            ctx.multiply(self.fact(k)?, self.fact(sub(ctx, n, k)?)?)?,
        )
    }

    fn factors(&self) -> Result<&[Expr], Error> {
        Ok(match self.ctx.view(self.body)? {
            NodeView::Call {
                function,
                arguments,
            } if function == B::Multiply.id() => arguments,
            _ => std::slice::from_ref(&self.body),
        })
    }

    fn symbols(&self) -> Result<Vec<Expr>, Error> {
        let lambda = self.ctx.lambda(1, self.body)?;
        Ok(verin_rewriting::free_symbols(self.ctx, lambda)?
            .into_iter()
            .filter(|&x| x != self.n)
            .collect())
    }
}

/// Compare factorial/Gamma products without depending on the grouping of
/// their denominators or the presentation of an affine argument. Match
/// each signed factor separately: no cancellation may erase a pole.
fn same_product(ctx: &Ctx<'_>, variables: &[Expr], lhs: Expr, rhs: Expr) -> Result<bool, Error> {
    type Factor = (FunctionId, Poly, bool);

    fn factors(
        ctx: &Ctx<'_>,
        ring: &Ring<'_, '_>,
        expr: Expr,
    ) -> Result<Option<Vec<Factor>>, Error> {
        let mut stack = vec![(expr, false)];
        let mut result = Vec::new();
        let minus_one = int(ctx, -1)?;
        for _ in 0..32 {
            let Some((term, reciprocal)) = stack.pop() else {
                return Ok(Some(result));
            };
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(term)?
            else {
                return Ok(None);
            };
            match arguments {
                _ if function == B::Multiply.id() => {
                    if arguments.len() + stack.len() > 32 {
                        return Ok(None);
                    }
                    stack.extend(arguments.iter().map(|&a| (a, reciprocal)));
                }
                &[base, exponent] if function == B::Power.id() && exponent == minus_one => {
                    stack.push((base, !reciprocal));
                }
                &[arg] => {
                    let Some([arg]) = ring.read([arg])? else {
                        return Ok(None);
                    };
                    result.push((function, arg, reciprocal));
                }
                _ => return Ok(None),
            }
        }
        Ok(None)
    }

    if lhs == rhs {
        return Ok(true);
    }
    let ring = Ring::new(ctx, variables);
    let (Some(left), Some(mut right)) = (factors(ctx, &ring, lhs)?, factors(ctx, &ring, rhs)?)
    else {
        return Ok(false);
    };
    if left.len() != right.len() {
        return Ok(false);
    }
    for factor in left {
        let Some(i) = right.iter().position(|other| *other == factor) else {
            return Ok(false);
        };
        right.swap_remove(i);
    }
    Ok(true)
}
