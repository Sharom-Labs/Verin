//! Rebuilds the parts of an expression that mention an assumed expression,
//! bottom up through construction, so rules run again on the facts in
//! effect.

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, IdSet, Integer, NodeView,
    Truth,
};

pub(crate) struct Rebuild<'k> {
    keys: &'k IdSet<Expr>,
    mentions: IdMap<Expr, bool>,
    done: IdMap<Expr, Expr>,
    refine: bool,
    sibling: bool,
}

impl<'k> Rebuild<'k> {
    pub fn new(keys: &'k IdSet<Expr>, refine: bool, done: IdMap<Expr, Expr>) -> Rebuild<'k> {
        Rebuild {
            keys,
            mentions: IdMap::default(),
            done,
            refine,
            sibling: false,
        }
    }

    pub fn for_siblings(keys: &'k IdSet<Expr>) -> Self {
        let mut rebuild = Self::new(keys, false, IdMap::default());
        rebuild.sibling = true;
        rebuild
    }

    fn boundary(&self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if !self.sibling {
            return Ok(false);
        }
        Ok(match ctx.view(e)? {
            NodeView::Lambda { .. } | NodeView::Operator { .. } | NodeView::Guarded { .. } => true,
            NodeView::Call { function, .. } => ctx
                .registry()
                .function_descriptor(function)
                .is_none_or(|d| d.properties.holds_arguments || d.properties.keeps_argument_guards),
            _ => false,
        })
    }

    /// Whether `e` contains an assumed expression where a rebuild can reach
    /// it. Functions that hold their arguments (`hold`, `tuple`, and the
    /// binders `for_all` and `exists`) are not entered: a bound variable is
    /// not the free symbol the condition is about, and a hold keeps its
    /// contents as written.
    fn mentions(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
        if let Some(&known) = self.mentions.get(&e) {
            return Ok(known);
        }
        ctx.check()?;
        if self.boundary(ctx, e)? {
            self.mentions.insert(e, false);
            return Ok(false);
        }
        let mut found = self.keys.contains(&e);
        if !found {
            for child in reachable_children(ctx, e)? {
                if self.mentions(ctx, child)? {
                    found = true;
                    break;
                }
            }
        }
        self.mentions.insert(e, found);
        Ok(found)
    }

    /// `e` rebuilt, or `e` itself where nothing it contains is assumed.
    pub fn run(&mut self, ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
        if !self.mentions(ctx, e)? {
            return Ok(e);
        }
        if let Some(&done) = self.done.get(&e) {
            return Ok(done);
        }
        ctx.check()?;
        let rebuilt = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Piecewise.id() => self.piecewise(ctx, arguments)?,
            NodeView::Call {
                function,
                arguments,
            } if function == F::And.id()
                || function == F::Or.id()
                || function == F::Implies.id() =>
            {
                // An undefined suffix does not make a short-circuited
                // connective undefined. Keep the suffix under the guard
                // when reaching it depends on a still unknown prefix.
                let mut result = Vec::new();
                let mut conditional = false;
                let stop = if function == F::Or.id() {
                    Truth::True
                } else {
                    Truth::False
                };
                for (i, &arg) in arguments.iter().enumerate() {
                    let part = match self.run(ctx, arg) {
                        Err(Error {
                            kind: ErrorKind::Undefined { .. },
                            ..
                        }) if conditional => {
                            result.extend_from_slice(&arguments[i..]);
                            break;
                        }
                        r => r?,
                    };
                    result.push(part);
                    // Only the following operands depend on this truth value.
                    // Deciding each final suffix re-walks an implication chain.
                    if i + 1 == arguments.len() {
                        break;
                    }
                    let truth = verin_core_functions::decide(ctx, part)?;
                    if truth == stop {
                        result.extend_from_slice(&arguments[i + 1..]);
                        break;
                    }
                    conditional |= matches!(truth, Truth::Unknown | Truth::UnknownWith(_));
                }
                ctx.construct(function, &result)?
            }
            NodeView::Call {
                function,
                arguments,
            } if !holds_arguments(ctx, function) => {
                let arguments = self.all(ctx, arguments)?;
                let result = ctx.construct(function, &arguments)?;
                if self.refine {
                    negative_root(ctx, result)?
                } else {
                    result
                }
            }
            NodeView::Apply { head, arguments } => {
                let head = self.run(ctx, head)?;
                let arguments = self.all(ctx, arguments)?;
                ctx.apply(head, &arguments)?
            }
            NodeView::Lambda { arity, body } => {
                let body = self.run(ctx, body)?;
                ctx.lambda(arity, body)?
            }
            NodeView::Guarded { value, conditions } => {
                let value = self.run(ctx, value)?;
                let conditions = self.all(ctx, conditions)?;
                ctx.guarded(value, &conditions)?
            }
            _ => e,
        };
        self.done.insert(e, rebuilt);
        Ok(rebuilt)
    }

    /// Branch values are not strict arguments. A dead reciprocal must
    /// never turn an otherwise defined piecewise value into an error. If a
    /// later branch becomes undefined, leave it in place (do not fall through).
    fn piecewise(&mut self, ctx: &Ctx<'_>, args: &[Expr]) -> Result<Expr, Error> {
        let mut out = Vec::new();
        for pair in args.as_chunks::<2>().0 {
            let condition = match self.run(ctx, pair[1]) {
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) if !out.is_empty() => pair[1],
                r => r?,
            };
            let truth = verin_core_functions::decide(ctx, condition)?;
            if truth == Truth::False {
                continue;
            }
            let value = match self.run(ctx, pair[0]) {
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) if !out.is_empty() || truth != Truth::True => pair[0],
                r => r?,
            };
            out.extend([value, condition]);
            if truth == Truth::True {
                break;
            }
        }
        if out.is_empty() {
            return Err(Error::new(
                ErrorKind::Undefined { condition: None },
                "no piecewise branch holds under this assumption",
            ));
        }
        ctx.construct_builtin(F::Piecewise, &out)
    }

    fn all(&mut self, ctx: &Ctx<'_>, items: &[Expr]) -> Result<Vec<Expr>, Error> {
        items.iter().map(|&item| self.run(ctx, item)).collect()
    }
}

fn holds_arguments(ctx: &Ctx<'_>, function: verin_kernel::FunctionId) -> bool {
    ctx.registry()
        .function_descriptor(function)
        .is_none_or(|descriptor| descriptor.properties.holds_arguments)
}

fn reachable_children(ctx: &Ctx<'_>, e: Expr) -> Result<Vec<Expr>, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Call {
            function,
            arguments,
        } if !holds_arguments(ctx, function) => arguments.to_vec(),
        NodeView::Apply { head, arguments } => {
            let mut children = vec![head];
            children.extend_from_slice(arguments);
            children
        }
        NodeView::Lambda { body, .. } => vec![body],
        NodeView::Guarded { value, conditions } => {
            let mut children = vec![value];
            children.extend_from_slice(conditions);
            children
        }
        _ => Vec::new(),
    })
}

/// The principal square root is the nonnegative root. Construction already
/// handles the other sign. No rewrite for a complex or infinite argument.
fn negative_root(ctx: &Ctx<'_>, e: Expr) -> Result<Expr, Error> {
    if let NodeView::Call {
        function,
        arguments: [square, half],
    } = ctx.view(e)?
        && function == F::Power.id()
        && let NodeView::Rational(r) = ctx.view(*half)?
        && r.numerator() == &Integer::ONE
        && r.denominator() == &Integer::from_i64(2)
        && let NodeView::Call {
            function,
            arguments: [base, two],
        } = ctx.view(*square)?
        && function == F::Power.id()
        && matches!(ctx.view(*two)?,NodeView::Integer(n) if n==&Integer::from_i64(2))
        && ctx.facts(*base)?.is_finite_scalar()
        && ctx.facts(*base)?.bits.contains(FactBits::NONPOSITIVE)
    {
        return ctx.multiply(ctx.integer(Integer::from_i64(-1))?, *base);
    }
    Ok(e)
}
