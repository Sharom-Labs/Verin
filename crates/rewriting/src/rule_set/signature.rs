//! Signatures: a 128-bit summary of the heads and parts an expression
//! contains, so a rule whose pattern needs a head or part the subject lacks
//! is skipped with one mask test.
//!
//! The low 64 bits hold function heads, the high 64 bits whole parts (by
//! content hash). A pattern's signature has a bit only for what every
//! subject it matches must contain: heads of calls that cannot be skipped
//! by defaults, and parts without placeholders.

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};

use cedar_kernel::{Ctx, Error, Expr, FunctionId, NodeView};

use crate::matching::pattern::optional;
use crate::matching::{CallKind, Pattern, Variable};

pub(crate) fn head_bit(function: FunctionId) -> u128 {
    let mut hasher = DefaultHasher::new();
    function.hash(&mut hasher);
    1u128 << (hasher.finish() % 64)
}

pub(crate) fn part_bit(ctx: &Ctx<'_>, e: Expr) -> u128 {
    1u128 << (64 + (ctx.content_hash(e) % 64) as u32)
}

/// What every subject `p` matches must contain.
pub(crate) fn of_pattern(ctx: &Ctx<'_>, p: &Pattern, variables: &[Variable]) -> u128 {
    match p {
        Pattern::Literal(e) => part_bit(ctx, *e),
        Pattern::Variable(_) => 0,
        Pattern::Call {
            function,
            arguments,
            kind,
        } => {
            let mut bits = 0;
            for argument in arguments.iter() {
                bits |= of_pattern(ctx, argument, variables);
            }
            if !skippable(arguments, *kind, variables) {
                bits |= head_bit(*function);
            }
            bits
        }
        Pattern::Apply { head, arguments } => arguments
            .iter()
            .fold(of_pattern(ctx, head, variables), |bits, argument| {
                bits | of_pattern(ctx, argument, variables)
            }),
    }
}

/// The number of arguments that cannot be absent.
pub(crate) fn mandatory(arguments: &[Pattern], variables: &[Variable]) -> usize {
    arguments
        .iter()
        .filter(|argument| !optional(argument, variables))
        .count()
}

/// Whether a call pattern can match a subject that is not a call of its
/// function: an ordered call with defaults collapses onto its one other
/// argument, and an associative call with fewer than two arguments that
/// must be present matches a single term.
pub(crate) fn skippable(arguments: &[Pattern], kind: CallKind, variables: &[Variable]) -> bool {
    let mandatory = mandatory(arguments, variables);
    match kind {
        CallKind::Ordered => mandatory == 1 && arguments.len() > 1,
        CallKind::Commutative => false,
        CallKind::AssociativeCommutative => mandatory < 2,
    }
}

/// Signatures of subjects, memoized: each node is summarized once.
#[derive(Default)]
pub(crate) struct Signatures {
    known: HashMap<Expr, u128>,
}

impl Signatures {
    pub(crate) fn of(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<u128, Error> {
        if let Some(&bits) = self.known.get(&e) {
            return Ok(bits);
        }
        let mut bits = part_bit(ctx, e);
        match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => {
                bits |= head_bit(function);
                for &argument in arguments {
                    bits |= self.of(ctx, argument)?;
                }
            }
            NodeView::Apply { head, arguments } => {
                bits |= self.of(ctx, head)?;
                for &argument in arguments {
                    bits |= self.of(ctx, argument)?;
                }
            }
            NodeView::Guarded { value, .. } => bits |= self.of(ctx, value)?,
            _ => {}
        }
        self.known.insert(e, bits);
        Ok(bits)
    }
}
