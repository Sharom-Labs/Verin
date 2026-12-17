//! A series' remainder, as printed: the last term of a whole expression,
//! `1 + x + O(x²)`, with the approach after it when the remainder alone
//! does not say where the expansion is: `O(x², x → 0⁺)`, `O(1/x, x → ∞)`,
//! `O((x - b)², x → b)`.
//!
//! ```text
//! big_o    = "O(" sum [ "," sum "→" approach ] ")"
//! approach = sum [ "⁺" | "⁻" ] | "∞" | "-∞"
//! ```
//!
//! `O` means this only when no function or symbol is named `O`. The parser
//! hands the parts to the calculus area as `series_from_parts(terms,
//! remainder[, variable, point, side])`, whose construction makes the
//! series value (side codes as stored: `0`, `1`, `-1`, and `2`, `-2` for
//! `∞`, `-∞` with the point `0`).

use cedar_kernel::{Decorations, Error, Expr, Integer};

use super::Parser;
use crate::token::Kind;

/// The internal head the calculus area registers (see its
/// `series::reading`).
const SERIES_FROM_PARTS: &str = "series_from_parts";

/// A remainder read inside a sum, waiting for the sum's other terms.
pub(super) struct BigO {
    /// The remainder, then the variable, point, and side code if written.
    pub(super) parts: Vec<Expr>,
    /// Token positions of `O` and just after its `)`.
    pub(super) start: usize,
    pub(super) end: usize,
}

const PLACEMENT: &str = "O(...) is a series' remainder: it can only be the last term of a whole expression, as in x + O(x²)";

impl<'w> Parser<'_, 'w, '_> {
    /// Whether `O` followed by `(` is a series' remainder here.
    pub(super) fn is_big_o(&self, name: &str, decorations: &Decorations) -> bool {
        name == "O"
            && decorations.is_empty()
            && self.ctx.registry().function("O").is_none()
            && self.ctx.existing_symbol("O", decorations).is_none()
            && self.ctx.registry().function(SERIES_FROM_PARTS).is_some()
    }

    /// After `O(`: the remainder and the approach, through `)`. The value
    /// stands in for the term until the sum around it is complete.
    pub(super) fn big_o(&mut self, start: usize) -> Result<Expr, Error> {
        let open = &self.tokens[start];
        let (from, to) = (open.start, open.end);
        if self.nesting > 0 || self.big_o.is_some() {
            return Err(self.source.error(from, to, PLACEMENT));
        }
        self.nesting += 1;
        let mut parts = vec![self.sum()?];
        if self.peek().kind == Kind::Comma {
            self.advance();
            parts.push(self.sum()?);
            self.expect(Kind::Approaches)?;
            let (point, side) = self.approach()?;
            parts.push(point);
            parts.push(self.ctx.integer(Integer::from_i64(side))?);
        }
        self.expect(Kind::Close)?;
        self.nesting -= 1;
        self.big_o = Some(BigO {
            parts,
            start,
            end: self.position,
        });
        self.ctx.integer(Integer::ZERO)
    }

    /// After `→`: the point and the side code.
    fn approach(&mut self) -> Result<(Expr, i64), Error> {
        let infinity = |kind: &Kind| {
            matches!(
                kind,
                Kind::Reserved {
                    character: '∞', ..
                }
            )
        };
        let zero = self.ctx.integer(Integer::ZERO)?;
        if infinity(&self.peek().kind) {
            self.advance();
            return Ok((zero, 2));
        }
        if self.peek().kind == Kind::Minus
            && infinity(&self.tokens[(self.position + 1).min(self.tokens.len() - 1)].kind)
        {
            self.advance();
            self.advance();
            return Ok((zero, -2));
        }
        let marks = std::mem::replace(&mut self.side_marks, true);
        let point = self.sum();
        self.side_marks = marks;
        let point = point?;
        let side = match &self.peek().kind {
            Kind::Superscript(mark) if mark == "+" => 1,
            Kind::Superscript(mark) if mark == "-" => -1,
            _ => 0,
        };
        if side != 0 {
            self.advance();
        }
        Ok((point, side))
    }

    /// The sum of `terms` with the remainder read among them (at token
    /// positions `range`), as a series; an error if the remainder was not
    /// one whole term of this sum.
    pub(super) fn series(
        &mut self,
        terms: Vec<Expr>,
        remainder_term: usize,
    ) -> Result<Expr, Error> {
        let Some(big_o) = self.big_o.take() else {
            unreachable!("called with a remainder read")
        };
        let mut others = terms;
        others.remove(remainder_term);
        let terms = match others.as_slice() {
            [] => self.ctx.integer(Integer::ZERO)?,
            [only] => *only,
            _ => self.construct(cedar_kernel::BuiltinFunction::Add, &others)?,
        };
        let mut arguments = vec![terms];
        arguments.extend(big_o.parts);
        let Some(head) = self.ctx.registry().function(SERIES_FROM_PARTS) else {
            unreachable!("checked by is_big_o")
        };
        self.ctx.construct(head, &arguments)
    }

    /// An error at the remainder read at `big_o`, which is not a whole term
    /// of a whole expression.
    pub(super) fn misplaced(&self, big_o: &BigO) -> Error {
        let (from, to) = (
            self.tokens[big_o.start].start,
            self.tokens[big_o.end.saturating_sub(1)].end,
        );
        self.source.error(from, to, PLACEMENT)
    }
}
