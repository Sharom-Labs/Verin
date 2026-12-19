//! Associative, noncommutative matching. Each variable can bind one
//! item or a contiguous product; it never permutes the subject.

use verin_kernel::{Error, Expr, FunctionId};

use super::{Matcher, Next, Pattern, pattern};

impl<'c, 'w> Matcher<'c, 'w> {
    pub(super) fn associative_ordered(
        &mut self,
        function: FunctionId,
        patterns: &[Pattern],
        items: &[Expr],
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        self.tick()?;
        let Some((first, rest)) = patterns.split_first() else {
            return if items.is_empty() {
                next(self)
            } else {
                Ok(false)
            };
        };
        let Some(available) = items
            .len()
            .checked_sub(pattern::mandatory(rest, self.variables))
        else {
            return Ok(false);
        };
        if let Pattern::Variable(slot) = first {
            let minimum = if rest.is_empty() { available.max(1) } else { 1 };
            for count in minimum..=available {
                self.tick()?;
                let (group, tail) = items.split_at(count);
                let value = if let [only] = group {
                    *only
                } else {
                    self.ctx.construct(function, group)?
                };
                if self.bind(*slot, value, &mut |m| {
                    m.associative_ordered(function, rest, tail, next)
                })? {
                    return Ok(true);
                }
            }
            if pattern::optional(first, self.variables) {
                return self.bind_default(*slot, &mut |m| {
                    m.associative_ordered(function, rest, items, next)
                });
            }
        } else if available > 0 {
            return self.match_one(first, items[0], &mut |m| {
                m.associative_ordered(function, rest, &items[1..], next)
            });
        }
        Ok(false)
    }
}
