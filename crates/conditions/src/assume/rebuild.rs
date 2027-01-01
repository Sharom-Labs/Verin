//! Rebuilds the parts of an expression that mention an assumed expression,
//! bottom up through construction, so rules run again on the facts in
//! effect. A fact about a symbol stays outside the calls that bind it.

use verin_kernel::{
    ArgumentScope, BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, IdSet,
    Integer, NodeView, SymbolScope, Truth,
};

pub(crate) struct Rebuild {
    keys: IdSet<Expr>,
    /// Keys known to equal a literal.
    replacements: IdMap<Expr, Expr>,
    mentions: IdMap<Expr, bool>,
    done: IdMap<Expr, Expr>,
    refine: bool,
    sibling: bool,
    /// One for the inside of binders, per set of expressions that mean
    /// something else there. Results hold only for the facts they were
    /// built with.
    inside: Vec<(IdSet<Expr>, Rebuild)>,
}

/// What an expression that is entered binds.
#[derive(Clone, Copy)]
enum Binds<'a> {
    Symbols(&'a [Expr]),
    Slots,
}

impl Rebuild {
    pub fn new(keys: IdSet<Expr>, refine: bool, replacements: IdMap<Expr, Expr>) -> Rebuild {
        Rebuild {
            keys,
            mentions: IdMap::default(),
            done: replacements.clone(),
            replacements,
            refine,
            sibling: false,
            inside: Vec::new(),
        }
    }

    pub fn for_siblings(keys: IdSet<Expr>) -> Self {
        let mut rebuild = Self::new(keys, false, IdMap::default());
        rebuild.sibling = true;
        rebuild
    }

    /// Runs `body` with what is still known inside a binder. A fact about
    /// an expression that mentions a bound symbol (or slot) is about
    /// another one than the symbol bound there.
    fn enter(
        &mut self,
        ctx: &Ctx<'_>,
        binds: Binds<'_>,
        body: impl FnOnce(&mut Rebuild, &Ctx<'_>) -> Result<Expr, Error>,
    ) -> Result<Expr, Error> {
        let mut dropped = IdSet::default();
        for key in ctx.assumed_expressions().chain(self.keys.iter().copied()) {
            ctx.check()?;
            if changes_meaning(ctx, key, binds)? {
                dropped.insert(key);
            }
        }
        if dropped.is_empty() {
            return body(self, ctx);
        }
        let index = match self.inside.iter().position(|(known, _)| *known == dropped) {
            Some(index) => index,
            None => {
                let keys = self.keys.difference(&dropped).copied().collect();
                let replacements = self
                    .replacements
                    .iter()
                    .filter(|(key, _)| !dropped.contains(*key))
                    .map(|(&key, &literal)| (key, literal))
                    .collect();
                let mut inner = Rebuild::new(keys, self.refine, replacements);
                inner.sibling = self.sibling;
                self.inside.push((dropped.clone(), inner));
                self.inside.len() - 1
            }
        };
        let inner = &mut self.inside[index].1;
        ctx.without_assumed_facts(&dropped, |ctx| body(inner, ctx))
    }

    /// A call that binds symbols: its registration says which, and where.
    /// The call itself is built with what holds inside, too.
    fn binder(
        &mut self,
        ctx: &Ctx<'_>,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
        scope: SymbolScope<'_>,
    ) -> Result<Expr, Error> {
        let mut new = arguments.to_vec();
        for (index, part) in new.iter_mut().enumerate() {
            if scope.argument(index) == ArgumentScope::Outside {
                *part = self.run(ctx, *part)?;
            }
        }
        self.enter(ctx, Binds::Symbols(scope.bound()), |inner, ctx| {
            for (index, part) in new.iter_mut().enumerate() {
                if scope.argument(index) != ArgumentScope::Outside {
                    *part = inner.run(ctx, *part)?;
                }
            }
            ctx.construct(function, &new)
        })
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
                let result = match ctx.symbol_scope(function, arguments)? {
                    Some(scope) => self.binder(ctx, function, arguments, scope)?,
                    None => ctx.construct(function, &self.all(ctx, arguments)?)?,
                };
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
                let body = self.enter(ctx, Binds::Slots, |inner, ctx| inner.run(ctx, body))?;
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
    /// A test decided false is false only where it is defined: construction
    /// drops its branch if the test is total and keeps it otherwise.
    fn piecewise(&mut self, ctx: &Ctx<'_>, args: &[Expr]) -> Result<Expr, Error> {
        let mut out = Vec::new();
        // Whether an earlier branch may be chosen.
        let mut open = false;
        for pair in args.as_chunks::<2>().0 {
            let condition = match self.run(ctx, pair[1]) {
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) if open => pair[1],
                r => r?,
            };
            let truth = verin_core_functions::decide(ctx, condition)?;
            if truth == Truth::False {
                out.extend([pair[0], condition]);
                continue;
            }
            let value = match self.run(ctx, pair[0]) {
                Err(Error {
                    kind: ErrorKind::Undefined { .. },
                    ..
                }) if open || truth != Truth::True => pair[0],
                r => r?,
            };
            out.extend([value, condition]);
            open = true;
            if truth == Truth::True {
                break;
            }
        }
        if !open {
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

/// Whether `key` mentions something that is bound here.
fn changes_meaning(ctx: &Ctx<'_>, key: Expr, binds: Binds<'_>) -> Result<bool, Error> {
    match binds {
        Binds::Slots => Ok(ctx.lift_slots(key, 1)? != key),
        Binds::Symbols(bound) => {
            for &symbol in bound {
                if ctx.has_free_symbol(key, symbol)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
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
