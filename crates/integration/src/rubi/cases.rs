//! Complete case splits when a rule's condition is undecided on the
//! parameters (docs/design/integration.md, "Answers that depend on
//! parameters"; the same depth as the algorithms, `DEEPEST_CASE`).
//!
//! - **`u ≠ 0`** undecided: the rule's answer holds under `u ≠ 0`. The
//!   points with `u = 0` get their own branches, found by solving `u = 0`
//!   for a parameter `p` in which `u` is linear (`u = k·p + r`): the
//!   integrand with `p = -r/k` is integrated again. When `k` is not a
//!   number, the points with `k = 0` come first, the same way, so the
//!   substitution only meets `k ≠ 0`. A `u` that is not linear in any
//!   parameter keeps the answer under `u ≠ 0` and the otherwise branch is
//!   the unevaluated integral.
//! - **Other conditions** undecided (signs, integrality, `or`): the rule
//!   does not fire. In the certified rules, sign conditions bound exponents
//!   (`p > 0`, `m > 1`); splitting a symbolic exponent's sign would not
//!   end, even for rules with a fractional-power proof.
//!
//! Branches are tried in order, so each holds wherever its condition does:
//! a branch's value is the integral of the integrand under that condition,
//! found again from the start. Branches whose integrand is undefined there
//! (`1/a` at `a = 0`) are left out: the integrand has no antiderivative to
//! give on them.

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView};

use super::{Agenda, Rubi};
use crate::operation::DEEPEST_CASE;

/// The pieces of a case split: `(value, condition)` pairs in order.
type Branches = Vec<(Expr, Expr)>;

impl Rubi<'_, '_, '_> {
    /// `u` when `condition` is `u ≠ 0` with `u` free of the variable.
    /// Strip a nonzero numeric coefficient so that e.g. `b ≠ 0` and
    /// `2b ≠ 0` describe the same premise.
    pub(super) fn nonzero_parameter(&self, condition: Expr) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let NodeView::Call {
            function,
            arguments: &[left, right],
        } = ctx.view(condition)?
        else {
            return Ok(None);
        };
        if function != BuiltinFunction::NotEqual.id() {
            return Ok(None);
        }
        let difference = if is_zero(ctx, right)? {
            left
        } else {
            ctx.add(
                left,
                ctx.multiply(ctx.integer(Integer::from_i64(-1))?, right)?,
            )?
        };
        if self.mentions_variable(difference)? {
            return Ok(None);
        }
        if let NodeView::Call {
            function,
            arguments,
        } = ctx.view(difference)?
            && function == BuiltinFunction::Multiply.id()
            && let [first, rest @ ..] = arguments
            && matches!(
                ctx.view(*first)?,
                NodeView::Integer(_) | NodeView::Rational(_)
            )
        {
            return ctx
                .construct_builtin(BuiltinFunction::Multiply, rest)
                .map(Some);
        }
        Ok(Some(difference))
    }

    /// `answer` (the rule's value where every `u ≠ 0` holds) as a complete
    /// case split over the points where some `u` vanishes.
    pub(super) async fn split_nonzero(
        &self,
        agenda: &Agenda,
        f: Expr,
        answer: Expr,
        nonzero: &[Expr],
        depth: u32,
    ) -> Result<Expr, Error> {
        let ctx = self.ctx();
        let zero = ctx.integer(Integer::ZERO)?;
        let mut branches = Branches::new();
        let mut uncovered = Vec::new();
        for &u in nonzero {
            match self.zero_cases(agenda, f, u, depth).await? {
                Some(found) => branches.extend(found),
                None => {
                    uncovered.push(ctx.construct_builtin(BuiltinFunction::NotEqual, &[u, zero])?)
                }
            }
        }
        let truth = ctx.construct_builtin(BuiltinFunction::True, &[])?;
        let mut arguments = Vec::with_capacity(2 * branches.len() + 4);
        for (value, condition) in branches {
            arguments.push(value);
            arguments.push(condition);
        }
        arguments.push(answer);
        if uncovered.is_empty() {
            arguments.push(truth);
        } else {
            arguments.push(match uncovered.as_slice() {
                [single] => *single,
                many => ctx.construct_builtin(BuiltinFunction::And, many)?,
            });
            arguments.push(self.integrator.unevaluated(f)?);
            arguments.push(truth);
        }
        ctx.construct_builtin(BuiltinFunction::Piecewise, &arguments)
    }

    /// Branches covering every point where `u = 0`, or `None`.
    async fn zero_cases(
        &self,
        agenda: &Agenda,
        f: Expr,
        mut u: Expr,
        depth: u32,
    ) -> Result<Option<Branches>, Error> {
        let ctx = self.ctx();
        if self.splits.get() >= DEEPEST_CASE {
            return Ok(None);
        }
        let mut ladder = Vec::new();
        let mut seen = cedar_kernel::IdSet::default();
        loop {
            ctx.check()?;
            if !seen.insert(u) {
                return Ok(None);
            }
            let Some((parameter, k, r)) = linear(ctx, u)? else {
                return Ok(None);
            };
            ladder.push((parameter, k, r));
            if matches!(ctx.view(k)?, NodeView::Integer(_) | NodeView::Rational(_)) {
                break;
            }
            u = k;
        }
        let mut branches = Branches::new();
        let minus_one = ctx.integer(Integer::from_i64(-1))?;
        for (parameter, k, r) in ladder.into_iter().rev() {
            let value = match ctx.multiply(ctx.multiply(minus_one, r)?, ctx.power(k, minus_one)?) {
                Ok(value) => value,
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
                Err(error) => return Err(error),
            };
            if let Some(branch) = self.branch(agenda, f, &[(parameter, value)], depth).await? {
                let condition =
                    ctx.construct_builtin(BuiltinFunction::Equal, &[parameter, value])?;
                branches.push((branch, condition));
            }
        }
        Ok(Some(branches))
    }

    /// `∫ f` with `replacements` made, one case level deeper: by the
    /// rules, else by the algorithms, else unevaluated. `None` when the
    /// integrand is undefined there.
    async fn branch(
        &self,
        agenda: &Agenda,
        f: Expr,
        replacements: &[(Expr, Expr)],
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let special = match cedar_rewriting::substitute(ctx, f, replacements) {
            Ok(special) => special,
            Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => return Ok(None),
            Err(error) => return Err(error),
        };
        self.splits.set(self.splits.get() + 1);
        // A replacement can change a premise (e.g. p ≠ 0 to 0 ≠ 0).
        // Do not carry the old assumptions into this coordinate.
        let previous = self.nonzero.take();
        let found = self.anything(agenda, special, depth + 1).await;
        self.nonzero.replace(previous);
        self.splits.set(self.splits.get() - 1);
        match found? {
            Some(value) => Ok(Some(value)),
            None => self.integrator.unevaluated(special).map(Some),
        }
    }
}

fn is_zero(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(matches!(ctx.view(e)?, NodeView::Integer(n) if n.signum() == 0))
}

/// The symbols in `e`, first occurrence first.
fn symbols(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    let mut found = Vec::new();
    let mut pending = vec![e];
    while let Some(e) = pending.pop() {
        match ctx.view(e)? {
            NodeView::Symbol(_) => {
                if !found.contains(&e) {
                    found.push(e);
                }
            }
            NodeView::Call { arguments, .. } => pending.extend(arguments.iter().rev()),
            _ => {}
        }
    }
    Ok(found)
}

/// `u = k·p + r` for a symbol `p` with `k` and `r` free of it, `k ≠ 0`
/// as an expression: read off the terms of `u` (a sum, or one term), each
/// of which is `p`, a product with exactly one factor `p`, or free of `p`.
fn linear(ctx: &Ctx<'_>, u: Expr) -> Result<Option<(Expr, Expr, Expr)>, Error> {
    let terms: Vec<Expr> = match ctx.view(u)? {
        NodeView::Call {
            function,
            arguments,
        } if function == BuiltinFunction::Add.id() => arguments.to_vec(),
        _ => vec![u],
    };
    'candidates: for p in symbols(ctx, u)? {
        let mut coefficients = Vec::new();
        let mut rest = Vec::new();
        for &term in &terms {
            if term == p {
                coefficients.push(ctx.integer(Integer::ONE)?);
                continue;
            }
            if !mentions(ctx, term, p)? {
                rest.push(term);
                continue;
            }
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(term)?
            else {
                continue 'candidates;
            };
            if function != BuiltinFunction::Multiply.id() {
                continue 'candidates;
            }
            let mut others = Vec::new();
            let mut seen = false;
            for &factor in arguments {
                if factor == p && !seen {
                    seen = true;
                } else if mentions(ctx, factor, p)? {
                    continue 'candidates;
                } else {
                    others.push(factor);
                }
            }
            if !seen {
                continue 'candidates;
            }
            coefficients.push(ctx.construct_builtin(BuiltinFunction::Multiply, &others)?);
        }
        if coefficients.is_empty() {
            continue;
        }
        let k = ctx.construct_builtin(BuiltinFunction::Add, &coefficients)?;
        if is_zero(ctx, k)? {
            continue;
        }
        let r = ctx.construct_builtin(BuiltinFunction::Add, &rest)?;
        return Ok(Some((p, k, r)));
    }
    Ok(None)
}

fn mentions(ctx: &Ctx<'_>, e: Expr, symbol: Expr) -> Result<bool, Error> {
    Ok(symbols(ctx, e)?.contains(&symbol))
}
