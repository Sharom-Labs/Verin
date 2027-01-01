//! Explicit piecewise folding. The walk chooses conditions before building
//! any branch values. The selected index is shared by equal condition lists.

use std::collections::HashMap;

use verin_kernel::{
    BuiltinFunction as F, Ctx, Error, ErrorKind, Expr, FunctionId, IdMap, IdSet, IncompleteLimit,
    Integer, NodeView, RegistrationError, RegistryBuilder, Truth, Value,
};

const NAME: &str = "distribute_piecewise";

pub fn register(builder: &mut RegistryBuilder) -> Result<(), RegistrationError> {
    IncompleteLimit::Branches.register(
        builder,
        NAME,
        "call again with a larger maximum_branches",
    )?;
    builder.operation(NAME, operation)
}

fn operation(ctx: &Ctx<'_>, args: &[Value]) -> Result<Value, Error> {
    let invalid = || {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: "maximum_branches".into(),
            },
            "use a nonnegative integer branch limit",
        )
    };
    let [Value::Expr(root), cap] = args else {
        return Err(invalid());
    };
    let maximum = match cap {
        Value::Nothing => usize::MAX,
        Value::Integer(n) if !n.is_negative() => n
            .to_i128()
            .and_then(|v| usize::try_from(v).ok())
            .unwrap_or(usize::MAX),
        _ => return Err(invalid()),
    };
    let root = ctx.force(*root)?;
    let mut plan = Fold {
        ctx,
        maximum,
        choices: HashMap::new(),
        path: Vec::new(),
        branches: Vec::new(),
        exhaustive: true,
        reached_limit: false,
    };
    let first = plan.find(root, &mut IdSet::default())?;
    if first.is_none() {
        return Ok(Value::Expr(root));
    }
    plan.expand(root, first)?;
    let result = if plan.reached_limit {
        ctx.incomplete_best(NAME, root, IncompleteLimit::Branches)?
    } else if plan.branches.is_empty() {
        return Err(Error::new(
            ErrorKind::Undefined { condition: None },
            "no piecewise branch gives a defined value",
        ));
    } else {
        if plan.exhaustive {
            *plan.branches.last_mut().expect("nonempty") = plan.truth(true)?;
        }
        ctx.construct_builtin(F::Piecewise, &plan.branches)?
    };
    Ok(Value::Expr(result))
}

/// Paths are ordered left to right. The polarity means we chose this test
/// or passed over that test (which must be *defined and false*, not undefined).
#[derive(Clone, Copy)]
struct Test(Expr, bool);

struct Fold<'c, 'w> {
    ctx: &'c Ctx<'w>,
    maximum: usize,
    choices: HashMap<Vec<Expr>, usize>,
    path: Vec<Test>,
    branches: Vec<Expr>,
    exhaustive: bool,
    reached_limit: bool,
}

impl<'w> Fold<'_, 'w> {
    /// The first unresolved piecewise choice reachable in the selected
    /// branches. A conditional value's tests are themselves evaluated in
    /// order, not moved out of their scope.
    fn find(&self, e: Expr, seen: &mut IdSet<Expr>) -> Result<Option<&'w [Expr]>, Error> {
        if !seen.insert(e) {
            return Ok(None);
        }
        self.ctx.check()?;
        let (head, arguments) = match self.ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Piecewise.id() => {
                let tests = tests(arguments);
                return match self.choices.get(&tests) {
                    Some(&index) => self.find(arguments[2 * index], seen),
                    None => Ok(Some(arguments)),
                };
            }
            NodeView::Call {
                function,
                arguments,
            } if self.strict(function) => (None, &arguments[..asked(function, arguments)]),
            NodeView::Apply { head, arguments } => (Some(head), arguments),
            NodeView::Guarded { value, conditions } => (Some(value), conditions),
            _ => return Ok(None),
        };
        for child in head.into_iter().chain(arguments.iter().copied()) {
            if let Some(found) = self.find(child, seen)? {
                return Ok(Some(found));
            }
        }
        Ok(None)
    }

    fn strict(&self, function: FunctionId) -> bool {
        function == F::Tuple.id()
            || self
                .ctx
                .registry()
                .function_descriptor(function)
                .is_some_and(|d| d.properties.strict())
    }

    fn expand(&mut self, root: Expr, split: Option<&'w [Expr]>) -> Result<(), Error> {
        if self.reached_limit {
            return Ok(());
        }
        let Some(arguments) = split else {
            let value = match self.build(root, &mut IdMap::default()) {
                Ok(value) => value,
                Err(error) if matches!(error.kind, ErrorKind::Undefined { .. }) => {
                    self.exhaustive = false;
                    return Ok(());
                }
                Err(error) => return Err(error),
            };
            // Applying a formula can reveal a piecewise value that was not
            // previously visible inside the application's strict arguments.
            if value != root {
                return self.expand(value, self.find(value, &mut IdSet::default())?);
            }
            if self.branches.len() / 2 == self.maximum {
                self.reached_limit = true;
                return Ok(());
            }
            let condition = self.condition()?;
            self.branches.extend([value, condition]);
            return Ok(());
        };
        let key = tests(arguments);
        let length = self.path.len();
        let mut has_fallback = false;
        for (index, &test) in key.iter().enumerate() {
            if self.reached_limit {
                break;
            }
            let truth = self.can_take(test)?;
            if truth != Truth::False {
                if truth != Truth::True {
                    self.path.push(Test(test, true));
                }
                self.choices.insert(key.clone(), index);
                let next = self.find(root, &mut IdSet::default())?;
                self.expand(root, next)?;
                self.choices.remove(&key);
                if truth == Truth::True {
                    has_fallback = true;
                    break;
                }
                self.path.pop();
                self.path.push(Test(test, false));
            }
        }
        self.exhaustive &= has_fallback;
        self.path.truncate(length);
        Ok(())
    }

    fn can_take(&self, test: Expr) -> Result<Truth, Error> {
        if let Some(prior) = self.path.iter().find(|prior| prior.0 == test) {
            return Ok(if prior.1 { Truth::True } else { Truth::False });
        }
        super::decide(self.ctx, test)
    }

    /// Compile a path to one condition, keeping the original read order
    /// when a test may be undefined. This integer indicator uses the same
    /// ordered Piecewise mechanism as the expression, including substitution.
    fn condition(&mut self) -> Result<Expr, Error> {
        let ctx = self.ctx;
        let total = self
            .path
            .iter()
            .all(|&Test(test, _)| self.simple_total(test));
        self.exhaustive &= total;
        match self.path.as_slice() {
            [] => return self.truth(true),
            [Test(test, positive)] => return self.polarity(*test, *positive),
            _ => {}
        }
        if total {
            let tests = self
                .path
                .iter()
                .map(|&Test(test, positive)| self.polarity(test, positive))
                .collect::<Result<Vec<_>, _>>()?;
            return ctx.construct_builtin(F::And, &tests);
        }
        let one = ctx.integer(Integer::ONE)?;
        let mut indicator = Vec::with_capacity(self.path.len() * 2 + 2);
        // Distinct adjacent rejection values prevent Piecewise from
        // merging the tests into a disjunction and losing their order.
        for (index, &Test(test, positive)) in self.path.iter().enumerate() {
            let rejected = ctx.integer(if index % 2 == 0 {
                Integer::ZERO
            } else {
                Integer::from_i64(2)
            })?;
            indicator.extend([rejected, self.polarity(test, !positive)?]);
        }
        indicator.extend([one, self.truth(true)?]);
        ctx.construct_builtin(
            F::Equal,
            &[ctx.construct_builtin(F::Piecewise, &indicator)?, one],
        )
    }

    /// A deliberately sufficient test for total predicates, used only to
    /// avoid emitting an ordered indicator for simple relations.
    fn simple_total(&self, test: Expr) -> bool {
        let Ok(NodeView::Call {
            function,
            arguments,
        }) = self.ctx.view(test)
        else {
            return false;
        };
        if [F::True, F::False].iter().any(|f| f.id() == function) {
            return true;
        }
        if [
            F::Equal,
            F::NotEqual,
            F::Less,
            F::LessOrEqual,
            F::Greater,
            F::GreaterOrEqual,
        ]
        .iter()
        .any(|f| f.id() == function)
        {
            return arguments.iter().all(|&a| {
                matches!(
                    self.ctx.view(a),
                    Ok(NodeView::Integer(_) | NodeView::Rational(_) | NodeView::Symbol(_))
                )
            });
        }
        false
    }

    fn truth(&self, yes: bool) -> Result<Expr, Error> {
        self.ctx
            .construct_builtin(if yes { F::True } else { F::False }, &[])
    }

    fn polarity(&self, test: Expr, positive: bool) -> Result<Expr, Error> {
        if positive {
            Ok(test)
        } else {
            self.ctx.construct_builtin(F::Not, &[test])
        }
    }

    fn build(&self, e: Expr, memo: &mut IdMap<Expr, Expr>) -> Result<Expr, Error> {
        if let Some(&built) = memo.get(&e) {
            return Ok(built);
        }
        self.ctx.check()?;
        let ctx = self.ctx;
        let built = match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } if function == F::Piecewise.id() => {
                let index = self.choices[&tests(arguments)];
                self.build(arguments[2 * index], memo)?
            }
            NodeView::Call {
                function,
                arguments,
            } if self.strict(function) => {
                let (always, rest) = arguments.split_at(asked(function, arguments));
                match self.children(always, memo)? {
                    Some(mut children) => {
                        children.extend_from_slice(rest);
                        ctx.construct(function, &children)?
                    }
                    None => e,
                }
            }
            NodeView::Apply { head, arguments } => {
                let new_head = self.build(head, memo)?;
                match self.children(arguments, memo)? {
                    Some(children) => ctx.apply(new_head, &children)?,
                    None if new_head != head => ctx.apply(new_head, arguments)?,
                    None => e,
                }
            }
            NodeView::Guarded { value, conditions } => {
                let new_value = self.build(value, memo)?;
                match self.children(conditions, memo)? {
                    Some(children) => ctx.guarded(new_value, &children)?,
                    None if new_value != value => ctx.guarded(new_value, conditions)?,
                    None => e,
                }
            }
            _ => e,
        };
        memo.insert(e, built);
        Ok(built)
    }

    fn children(
        &self,
        children: &[Expr],
        memo: &mut IdMap<Expr, Expr>,
    ) -> Result<Option<Vec<Expr>>, Error> {
        let mut result = None;
        for (i, &child) in children.iter().enumerate() {
            let built = self.build(child, memo)?;
            if let Some(out) = &mut result {
                Vec::push(out, built);
            } else if built != child {
                let mut out = Vec::with_capacity(children.len());
                out.extend_from_slice(&children[..i]);
                out.push(built);
                result = Some(out);
            }
        }
        Ok(result)
    }
}

/// How many arguments a strict call always reads. A connective asks its
/// later operands only where the earlier ones leave it open, so a choice
/// inside them can't be made for the whole.
fn asked(function: FunctionId, arguments: &[Expr]) -> usize {
    if [F::And, F::Or, F::Implies]
        .iter()
        .any(|f| f.id() == function)
    {
        arguments.len().min(1)
    } else {
        arguments.len()
    }
}

fn tests(arguments: &[Expr]) -> Vec<Expr> {
    arguments.iter().skip(1).step_by(2).copied().collect()
}
