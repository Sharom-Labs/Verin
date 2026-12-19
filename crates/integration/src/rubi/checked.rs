//! Recognize inverse-wave compositions from the OSR input families before
//! retrying the elementary rules. Every lowering is an identity on the
//! real line. The pulled-back answer still needs the independent check
//! against the *original* input; a child rule cannot certify this move.

use super::{Agenda, Rubi};
use verin_kernel::{BuiltinFunction as B, Error, Expr, IdSet, Integer, NodeView, Truth};
use verin_rewriting::{decide_condition, is_complete, substitute_exact};

impl Rubi<'_, '_, '_> {
    pub(super) async fn inverse_wave_move(
        &self,
        agenda: &Agenda,
        f: Expr,
        depth: u32,
    ) -> Result<Option<Expr>, Error> {
        let ctx = self.ctx();
        let mut pending = vec![f];
        let mut seen = IdSet::default();
        let mut changes = vec![];
        let names = [
            ("arsinh", "sinh", false),
            ("sinh", "arsinh", false),
            ("artanh", "tanh", false),
            ("arcosh", "cosh", true),
        ];
        let heads =
            names.map(|(a, b, c)| (ctx.registry().function(a), ctx.registry().function(b), c));
        while let Some(part) = pending.pop() {
            if !seen.insert(part) {
                continue;
            }
            if seen.len() > 64 {
                return Ok(None);
            }
            let NodeView::Call {
                function,
                arguments,
            } = ctx.view(part)?
            else {
                continue;
            };
            if function == B::Power.id()
                && let &[outer, exponent] = arguments
                && crate::reading::integer_exponent(ctx, exponent)?
                    .is_some_and(|n| n != 0 && n % 2 == 0)
                && let NodeView::Call {
                    function: acosh,
                    arguments: &[inner],
                } = ctx.view(outer)?
                && Some(acosh) == heads[3].0
                && let NodeView::Call {
                    function: cosh,
                    arguments: &[u],
                } = ctx.view(inner)?
                && Some(cosh) == heads[3].1
                && self.integrator.is_real(u)?
            {
                // Even powers of |u| have the same value, including the
                // original pole when the exponent is negative.
                changes.push((part, ctx.power(u, exponent)?));
                continue;
            }
            if let &[inner] = arguments
                && let NodeView::Call {
                    function: inverse,
                    arguments: &[u],
                } = ctx.view(inner)?
                && let Some(&(_, _, needs_sign)) = heads
                    .iter()
                    .find(|&&(a, b, _)| a == Some(function) && b == Some(inverse))
                && self.integrator.is_real(u)?
            {
                // acosh(cosh(u))=|u|. Do not choose a side if neither sign
                // is known, and never infer a global arctan(tan(u))=u.
                let value = if needs_sign {
                    let zero = ctx.integer(Integer::ZERO)?;
                    let test = |head| ctx.construct_builtin(head, &[u, zero]);
                    if decide_condition(ctx, test(B::GreaterOrEqual)?)? == Truth::True {
                        u
                    } else if decide_condition(ctx, test(B::LessOrEqual)?)? == Truth::True {
                        ctx.multiply(ctx.integer(Integer::from_i64(-1))?, u)?
                    } else {
                        continue;
                    }
                } else {
                    u
                };
                changes.push((part, value));
                // A replacement does not need its descendants considered in this move.
                continue;
            }
            if [B::Add.id(), B::Multiply.id(), B::Power.id()].contains(&function) {
                pending.extend_from_slice(arguments);
            }
        }
        if changes.is_empty() || !self.charge()? {
            return Ok(None);
        }
        let reduced = substitute_exact(ctx, f, &changes)?;
        let mark = self.citations.borrow().len();
        let result = self
            .residual(agenda, reduced, self.variable(), depth + 1)
            .await;
        self.citations.borrow_mut().truncate(mark);
        let Some(value) = result? else {
            return Ok(None);
        };
        let value = self.integrator.with_derivative_guards(value)?;
        if is_complete(ctx, value)? && self.integrator.checked_candidate(f, value)? {
            Ok(Some(value))
        } else {
            Ok(None)
        }
    }
}
