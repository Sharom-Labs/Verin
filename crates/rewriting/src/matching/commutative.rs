//! Commutative and associative-commutative matching.
//!
//! The subject's arguments form a multiset (a bit mask over them). Pattern
//! arguments are taken in three groups:
//!
//! 1. parts without placeholders, each removing one equal argument (no
//!    search);
//! 2. other non-placeholder parts, each matched against one remaining
//!    argument, trying each distinct argument in order;
//! 3. placeholders, each taking one argument (commutative) or a nonempty
//!    subset combined with the function (associative-commutative), or, if
//!    it has a default, nothing. The last placeholder takes what is left.
//!
//! A subject that is not a call of the function counts as a one-argument
//! call for associative functions, so `a + b*x` with defaults matches `x`.
//!
//! The search is complete for these patterns: every way of distributing the
//! arguments is tried. Its cost is exponential in the number of placeholders
//! that sit directly under the function (each tries every subset of what is
//! left); in practice patterns have a few. Subjects with more than
//! [`MAXIMUM_ARGUMENTS`] arguments are not matched by these patterns.
//!
//! Two cases are checked by building the instantiated pattern and comparing
//! it with the subject: matches that used a default (which need not be the
//! identity), and products with arguments that do not commute (matrices,
//! where `Commutativity::AmongScalars` keeps their order).

use cedar_kernel::{Commutativity, Error, Expr, FactBits, FunctionId, NodeView};

use super::pattern::skippable;
use super::{Matcher, Next, Pattern};

/// Subject arguments are tracked in a 64-bit mask.
pub(crate) const MAXIMUM_ARGUMENTS: usize = 63;

struct Frame<'p> {
    whole: &'p Pattern,
    subject: Expr,
    function: FunctionId,
    associative: bool,
    elements: Vec<Expr>,
    compounds: Vec<&'p Pattern>,
    variables: Vec<u32>,
    /// Some argument does not commute, so order must be checked.
    order_matters: bool,
}

impl<'c, 'w> Matcher<'c, 'w> {
    pub(super) fn commutative(
        &mut self,
        whole: &Pattern,
        function: FunctionId,
        associative: bool,
        arguments: &[Pattern],
        s: Expr,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let ctx = self.ctx;
        let elements: Vec<Expr> = match ctx.view(s)? {
            NodeView::Call {
                function: g,
                arguments: items,
            } if g == function => items.to_vec(),
            _ if associative => vec![s],
            _ => return Ok(false),
        };
        if elements.len() > MAXIMUM_ARGUMENTS {
            return Ok(false);
        }
        if !associative && elements.len() != arguments.len() {
            return Ok(false);
        }
        let mut remaining: u64 = if elements.len() == 64 {
            u64::MAX
        } else {
            (1u64 << elements.len()) - 1
        };
        let mut compounds = Vec::new();
        let mut variables = Vec::new();
        for argument in arguments {
            match argument {
                Pattern::Literal(e) => {
                    let Some(index) = ones(remaining).find(|&i| elements[i] == *e) else {
                        return Ok(false);
                    };
                    remaining &= !(1 << index);
                }
                Pattern::Variable(index) => variables.push(*index),
                other => compounds.push(other),
            }
        }
        // The most constrained parts first: calls that must keep their head
        // fail fastest. A head no remaining argument has fails at once.
        let variables_of_rule = self.variables;
        compounds.sort_by_key(|p| match p {
            Pattern::Call {
                arguments, kind, ..
            } => skippable(arguments, *kind, variables_of_rule),
            _ => true,
        });
        for p in &compounds {
            if let Pattern::Call {
                function: head,
                arguments,
                kind,
            } = p
                && !skippable(arguments, *kind, variables_of_rule)
                && !has_head(ctx, &elements, remaining, *head)?
            {
                return Ok(false);
            }
        }
        let among_scalars = ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|d| d.properties.commutativity == Commutativity::AmongScalars);
        let mut order_matters = false;
        if among_scalars {
            for &element in &elements {
                if !ctx.facts(element)?.bits.contains(FactBits::SCALAR) {
                    order_matters = true;
                }
            }
        }
        let frame = Frame {
            whole,
            subject: s,
            function,
            associative,
            elements,
            compounds,
            variables,
            order_matters,
        };
        self.compounds(&frame, 0, remaining, false, next)
    }

    fn compounds(
        &mut self,
        frame: &Frame<'_>,
        index: usize,
        remaining: u64,
        defaulted: bool,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let Some(&p) = frame.compounds.get(index) else {
            return self.distribute(frame, 0, remaining, defaulted, next);
        };
        let mut tried: Vec<Expr> = Vec::new();
        for i in ones(remaining) {
            let element = frame.elements[i];
            if tried.contains(&element) {
                continue;
            }
            tried.push(element);
            let rest = remaining & !(1 << i);
            if self.match_one(p, element, &mut |m| {
                m.compounds(frame, index + 1, rest, defaulted, &mut *next)
            })? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn distribute(
        &mut self,
        frame: &Frame<'_>,
        index: usize,
        remaining: u64,
        defaulted: bool,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let Some(&variable) = frame.variables.get(index) else {
            if remaining != 0 {
                return Ok(false);
            }
            if (defaulted || frame.order_matters)
                && self.instantiate(frame.whole)? != frame.subject
            {
                return Ok(false);
            }
            return next(self);
        };
        if let Some(value) = self.bindings[variable as usize] {
            return self.remove_bound(frame, index, remaining, value, defaulted, next);
        }
        let last = index + 1 == frame.variables.len();
        if !frame.associative {
            let mut tried: Vec<Expr> = Vec::new();
            for i in ones(remaining) {
                let element = frame.elements[i];
                if tried.contains(&element) {
                    continue;
                }
                tried.push(element);
                let rest = remaining & !(1 << i);
                if self.bind(variable, element, &mut |m| {
                    m.distribute(frame, index + 1, rest, defaulted, &mut *next)
                })? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        // Nonempty subsets of what is left, in increasing mask order; the
        // last placeholder takes everything.
        let mut subset: u64 = 0;
        loop {
            subset = if last {
                if subset == remaining { 0 } else { remaining }
            } else {
                subset.wrapping_sub(remaining) & remaining
            };
            if subset == 0 {
                break;
            }
            let value = self.combine(frame, subset)?;
            let rest = remaining & !subset;
            if self.bind(variable, value, &mut |m| {
                m.distribute(frame, index + 1, rest, defaulted, &mut *next)
            })? {
                return Ok(true);
            }
        }
        if self.variables[variable as usize].default.is_some() {
            return self.bind_default(variable, &mut |m| {
                m.distribute(frame, index + 1, remaining, true, &mut *next)
            });
        }
        Ok(false)
    }

    /// A placeholder bound earlier in the match takes exactly its value:
    /// the value itself, or, for a call of the function, its arguments.
    fn remove_bound(
        &mut self,
        frame: &Frame<'_>,
        index: usize,
        remaining: u64,
        value: Expr,
        defaulted: bool,
        next: &mut Next<'_, 'c, 'w>,
    ) -> Result<bool, Error> {
        let parts: Vec<Expr> = match self.ctx.view(value)? {
            NodeView::Call {
                function,
                arguments,
            } if function == frame.function && frame.associative => arguments.to_vec(),
            _ => vec![value],
        };
        let mut rest = remaining;
        let mut found = true;
        for part in parts {
            match ones(rest).find(|&i| frame.elements[i] == part) {
                Some(i) => rest &= !(1 << i),
                None => {
                    found = false;
                    break;
                }
            }
        }
        if found && self.distribute(frame, index + 1, rest, defaulted, next)? {
            return Ok(true);
        }
        // A placeholder bound to its default may also be absent here.
        let variable = frame.variables[index] as usize;
        if self.variables[variable].default == Some(value) {
            return self.distribute(frame, index + 1, remaining, true, next);
        }
        Ok(false)
    }

    /// The arguments in `subset`, combined with the function (one argument
    /// is itself).
    fn combine(&self, frame: &Frame<'_>, subset: u64) -> Result<Expr, Error> {
        if subset.count_ones() == 1 {
            return Ok(frame.elements[subset.trailing_zeros() as usize]);
        }
        let items: Vec<Expr> = ones(subset).map(|i| frame.elements[i]).collect();
        self.ctx.construct(frame.function, &items)
    }
}

/// Whether some argument in `remaining` is a call of `head`.
fn has_head(
    ctx: &cedar_kernel::Ctx<'_>,
    elements: &[Expr],
    remaining: u64,
    head: FunctionId,
) -> Result<bool, Error> {
    for i in ones(remaining) {
        if let NodeView::Call { function, .. } = ctx.view(elements[i])?
            && function == head
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The indices of the set bits, lowest first.
fn ones(mask: u64) -> impl Iterator<Item = usize> {
    let mut mask = mask;
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}
