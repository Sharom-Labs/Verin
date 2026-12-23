//! Decode concrete summand families into a common symbolic shift problem.
//! Bounds and support must be proved before using the zero extension.

mod saalschuetz;
mod vandermonde;
mod weighted;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, NodeView, StandardDomain};

use crate::{div, int, sub};

use super::Spec;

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
