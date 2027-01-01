//! `derivative`: symbolic differentiation with respect to one symbol.
//!
//! One pass over the input DAG, memoized per node (handles are
//! hash-consed, so a shared subexpression is differentiated once), with
//! each node's dependence on the variables computed once and shared by
//! every derivative of the call (see [`dependence`]). Results are built by
//! ordinary construction, so they come out canonical: a sum's derivative
//! is one `Add` of its terms' derivatives, a product's the n-ary Leibniz
//! sum (one `Multiply` per factor that mentions the variable).
//!
//! Guards: the input's guards stay on the result; definedness lost by
//! dropping terms that do not mention the variable is added (see
//! [`definedness`]).

mod airy;
mod applied;
pub(crate) mod bessel;
mod beta;
pub(crate) mod complete_gamma;
mod complex_parts;
mod cuts;
mod definedness;
pub(crate) mod dependence;
mod elliptic;
mod hypergeometric;
mod integrals;
mod jacobi_elliptic;
pub(crate) mod lambert_lerch;
pub(crate) mod named;
mod named_rules;
mod parameterized_integrals;
mod piecewise;
mod rules;
mod trigonometric_integrals;
mod values;
mod zeta_polylog;

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, IdMap, Integer, NodeView, Value};

pub(crate) use airy::slope as airy_slope;

pub(crate) use definedness::Definedness;
use dependence::Dependence;
use named::NamedFunctions;

/// Differentiates expressions of one call: the masks and the definedness
/// requirements are shared by every derivative it takes; the memo of
/// derivatives belongs to one variable at a time.
pub(crate) struct Differentiator<'c, 'w> {
    ctx: &'c Ctx<'w>,
    dependence: Dependence,
    pub(crate) definedness: Definedness,
    /// The variable of the memo below.
    variable: usize,
    memo: IdMap<Expr, Expr>,
    /// The named elementary functions met so far.
    named_functions: NamedFunctions,
    /// Only operation recording collects a deduplicated list of rule references.
    pub(crate) cites: Option<Vec<verin_kernel::RuleTheorem>>,
    /// `NonpositiveReals()`, once a cut needs it.
    nonpositive_reals: Option<Expr>,
    zero: Expr,
    one: Expr,
}

impl<'c, 'w> Differentiator<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>, variables: Vec<Expr>) -> Result<Self, Error> {
        Ok(Differentiator {
            ctx,
            dependence: Dependence::new(ctx, variables)?,
            definedness: Definedness::default(),
            variable: 0,
            memo: IdMap::default(),
            named_functions: NamedFunctions::default(),
            cites: ctx.recording().then(Vec::new),
            nonpositive_reals: None,
            zero: ctx.integer(Integer::ZERO)?,
            one: ctx.integer(Integer::ONE)?,
        })
    }

    #[inline]
    fn cite(&mut self, name: &'static str) {
        if let Some(cites) = &mut self.cites {
            crate::certificates::cite(cites, name);
        }
    }

    /// The derivative of `e` (no guards on top) with respect to variable
    /// `index`. Terms it drops are recorded in `definedness`.
    pub(crate) fn derivative(&mut self, e: Expr, index: usize) -> Result<Expr, Error> {
        if index != self.variable {
            self.memo.clear();
            self.variable = index;
        }
        if !self.mentions(e)? {
            self.cite("Verin.Rules.derivativeConstant");
            self.definedness.add_term(self.ctx, e)?;
            return Ok(self.zero);
        }
        self.node(e)
    }

    fn current_variable(&self) -> Expr {
        self.dependence.variable(self.variable)
    }

    fn mentions(&mut self, e: Expr) -> Result<bool, Error> {
        self.dependence.mentions(self.ctx, e, self.variable)
    }

    /// The derivative of `e`, which mentions the variable.
    fn node(&mut self, e: Expr) -> Result<Expr, Error> {
        if let Some(&known) = self.memo.get(&e) {
            return Ok(known);
        }
        self.ctx.check()?;
        let result = match self.ctx.view(e)? {
            // The only symbol that mentions the variable is the variable.
            NodeView::Symbol(_) => {
                self.cite("Verin.Rules.derivativeVariable");
                self.one
            }
            // A call variable such as `q(t)` or a coordinate of a vector
            // symbol, each taken as independent in the current variable list.
            NodeView::Apply { .. } | NodeView::Call { .. }
                if e == self.dependence.variable(self.variable) =>
            {
                self.cite("Verin.Rules.derivativeVariable");
                self.one
            }
            NodeView::Apply { head, arguments } => self.application(e, head, arguments)?,
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments)?,
            NodeView::Guarded { value, conditions } => {
                self.definedness.add_conditions(conditions);
                self.derivative(value, self.variable)?
            }
            NodeView::Pending(_) => {
                let forced = self.ctx.force(e)?;
                self.derivative(forced, self.variable)?
            }
            _ => return Err(no_rule(self.ctx, e)),
        };
        self.memo.insert(e, result);
        Ok(result)
    }

    /// The derivative of an argument, recording it as dropped when it does
    /// not mention the variable.
    fn argument(&mut self, e: Expr) -> Result<Expr, Error> {
        if self.mentions(e)? {
            self.node(e)
        } else {
            Ok(self.zero)
        }
    }

    fn call(
        &mut self,
        e: Expr,
        function: verin_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        let is = |builtin: BuiltinFunction| function == builtin.id();
        if is(BuiltinFunction::Add) {
            self.cite("Verin.Rules.derivativeSum");
            return self.sum(arguments);
        }
        if is(BuiltinFunction::Multiply) {
            self.cite("Verin.Rules.derivativeProduct");
            return self.product(arguments);
        }
        if is(BuiltinFunction::Power) {
            return self.power(e, arguments[0], arguments[1]);
        }
        if is(BuiltinFunction::Piecewise) {
            return self.piecewise(arguments);
        }
        if is(BuiltinFunction::Hold) {
            return self.argument(arguments[0]);
        }
        if let Some(elementary) = rules::Elementary::of(function) {
            return self.elementary(e, elementary, arguments[0]);
        }
        match self.named_functions.of(self.ctx, function) {
            Some(named) => self.named(e, named, arguments),
            None if is_integral(self.ctx, function, arguments, self.current_variable()) => {
                self.cite("Verin.Rules.derivativeIntegral");
                // `integral(f, x)′ = f`: the unevaluated antiderivative.
                Ok(arguments[0])
            }
            None if self.ctx.registry().function("integral") == Some(function) => {
                if let Some(rule) = self.ctx.operation("_definite_endpoint_derivative")
                    && let Value::Expr(body) = self.ctx.call(
                        rule,
                        &[Value::Expr(e), Value::Expr(self.current_variable())],
                    )?
                {
                    Ok(body)
                } else {
                    Err(no_rule(self.ctx, e))
                }
            }
            None => self.complex_part(e, function, arguments[0]),
        }
    }

    /// One `Add` of the terms' derivatives; terms without the variable are
    /// dropped (their definedness is kept).
    fn sum(&mut self, terms: &[Expr]) -> Result<Expr, Error> {
        let mut derivatives = Vec::with_capacity(terms.len());
        for &term in terms {
            if self.mentions(term)? {
                let derivative = self.node(term)?;
                if derivative != self.zero {
                    derivatives.push(derivative);
                }
            } else {
                self.definedness.add_term(self.ctx, term)?;
            }
        }
        self.add(&derivatives)
    }

    /// The n-ary Leibniz rule: for each factor `a_i` with the variable,
    /// the product with `a_i` replaced by its derivative.
    fn product(&mut self, factors: &[Expr]) -> Result<Expr, Error> {
        // One varying factor is common, so keep the first Leibniz term
        // separately and avoid a heap buffer for short products.
        let mut first = None;
        let mut terms = Vec::new();
        let mut inline = [self.zero; 8];
        let mut heap = Vec::new();
        let buffer = if factors.len() <= inline.len() {
            let used = &mut inline[..factors.len()];
            used.copy_from_slice(factors);
            used
        } else {
            heap.extend_from_slice(factors);
            &mut heap
        };
        for (index, &factor) in factors.iter().enumerate() {
            if !self.mentions(factor)? {
                continue;
            }
            let derivative = self.node(factor)?;
            if derivative == self.zero {
                continue;
            }
            buffer[index] = derivative;
            let term = self.multiply(buffer)?;
            buffer[index] = factor;
            if let Some(prior) = first.take() {
                terms.push(prior);
                terms.push(term);
            } else if terms.is_empty() {
                first = Some(term);
            } else {
                terms.push(term);
            }
        }
        if let Some(term) = first {
            return Ok(term);
        }
        if terms.is_empty() {
            for &factor in factors {
                self.definedness.add_term(self.ctx, factor)?;
            }
        }
        self.add(&terms)
    }

    fn add(&self, terms: &[Expr]) -> Result<Expr, Error> {
        match terms {
            [] => Ok(self.zero),
            [only] => Ok(*only),
            _ => self.ctx.construct_builtin(BuiltinFunction::Add, terms),
        }
    }

    fn multiply(&self, factors: &[Expr]) -> Result<Expr, Error> {
        match factors {
            [] => Ok(self.one),
            [only] => Ok(*only),
            _ => self
                .ctx
                .construct_builtin(BuiltinFunction::Multiply, factors),
        }
    }
}

/// `integral(f, x)` (registered by `verin-integration`, the unevaluated
/// result of `integrate`) with `x` the variable of differentiation.
fn is_integral(
    ctx: &Ctx<'_>,
    function: verin_kernel::FunctionId,
    arguments: &[Expr],
    variable: Expr,
) -> bool {
    matches!(arguments, [_, x] if *x == variable)
        && ctx
            .registry()
            .function_descriptor(function)
            .is_some_and(|descriptor| {
                descriptor.name == "integral" && descriptor.decorations.is_empty()
            })
}

/// No rule for this part of the input (a matrix, a set, a condition, a
/// function without a derivative rule).
fn no_rule(ctx: &Ctx<'_>, e: Expr) -> Error {
    let what = match ctx.view(e) {
        Ok(NodeView::Call { function, .. }) => ctx
            .registry()
            .function_descriptor(function)
            .map(|descriptor| format!("the function {}", descriptor.name))
            .unwrap_or_else(|| "this function".into()),
        _ => "this kind of expression".into(),
    };
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "expression".into(),
        },
        format!(
            "derivative has no rule for {what}; it differentiates sums, products, powers, the elementary functions exp, log, sin, cos, tan, arcsin, arccos, arctan, arctan_xy, sinh, cosh, tanh, arsinh, arcosh, and artanh, and abs, sign, conjugate, real_part, imaginary_part, and phase"
        ),
    )
}

/// A variable to differentiate with respect to: a symbol, or a call of an
/// undefined function (`q(t)`, `q′(t)`), taken as an independent variable.
/// A declared function itself (`q`) is not one.
pub(crate) fn variable_argument(
    ctx: &Ctx<'_>,
    operation: &str,
    e: Expr,
    parameter: &str,
) -> Result<Expr, Error> {
    let invalid = |message: String| {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: parameter.into(),
            },
            message,
        )
    };
    match ctx.view(e)? {
        NodeView::Symbol(_) if verin_sets::derivative_of::is_declared_function(ctx, e)? => {
            Err(invalid(format!(
                "{operation} differentiates with respect to values, and this is a function; differentiate with respect to a call of it, such as q(t)"
            )))
        }
        NodeView::Symbol(_) => Ok(e),
        NodeView::Apply { head, .. }
            if verin_sets::derivative_of::is_differentiable_head(ctx, head)? =>
        {
            Ok(e)
        }
        _ => Err(invalid(format!(
            "{operation} differentiates with respect to symbols, such as Symbol(\"x\"), or calls of undefined functions, such as q(t)"
        ))),
    }
}

/// A pending integral may publish a checked structural derivative for its
/// own integration variable. Budget wrappers and recordings still observe
/// the original invocation (including its method and certificate path).
fn integral_derivative(ctx: &Ctx<'_>, e: Expr, variable: Expr) -> Result<Option<Expr>, Error> {
    if ctx.recording()
        || !ctx
            .pending_operation(e)?
            .is_some_and(|id| ctx.registry().operation_name(id) == "integrate")
    {
        return Ok(None);
    }
    let facts = ctx.facts(e)?;
    let read = |name| {
        let key = ctx.fact_slot(name)?;
        facts
            .slots
            .iter()
            .find(|(slot, _)| *slot == key)
            .map(|(_, value)| Expr::from_bits(value.0))
    };
    Ok(if read("integrate.derivative_variable") == Some(variable) {
        read("integrate.derivative_body")
    } else {
        None
    })
}

/// `derivative(expression, variable, order)`.
pub(crate) fn derivative_operation(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Value, Error> {
    let [
        Value::Expr(expression),
        Value::Expr(variable),
        Value::Integer(order),
    ] = arguments
    else {
        return Err(crate::invalid(
            "expression",
            "derivative takes an expression, a variable, and an order",
        ));
    };
    let variable = variable_argument(ctx, "derivative", *variable, "variable")?;
    let order = order
        .to_i64()
        .filter(|order| (0..=u32::MAX as i64).contains(order))
        .ok_or_else(|| crate::invalid("order", "the order must be a nonnegative integer"))?;
    if order == 1
        && let Some(body) = integral_derivative(ctx, *expression, variable)?
    {
        return Ok(Value::Expr(body));
    }
    if order == 1
        && !ctx.recording()
        && ctx
            .pending_operation(*expression)?
            .is_some_and(|id| ctx.registry().operation_name(id) == "integrate")
        && let Some(rule) = ctx.operation("_definite_endpoint_derivative")
        && let Value::Expr(body) =
            ctx.call(rule, &[Value::Expr(*expression), Value::Expr(variable)])?
    {
        return Ok(Value::Expr(body));
    }
    // Only the certified-by-construction observation above bypasses force.
    // Retain eager handling of all other operand trees and of order zero.
    let expression = ctx.force_tree(*expression)?;
    let (result, cites) = derivative(ctx, expression, variable, order as u32)?;
    if ctx.recording() {
        crate::certificates::record_derivative(
            ctx, arguments, expression, variable, order, result, cites,
        )?;
    }
    Ok(Value::Expr(result))
}

/// The `order`-th derivative of `expression` with respect to `variable`,
/// with the input's guards and any definedness lost. An explicit matrix is
/// differentiated entry by entry.
pub(crate) fn derivative(
    ctx: &Ctx<'_>,
    expression: Expr,
    variable: Expr,
    order: u32,
) -> Result<(Expr, Vec<verin_kernel::RuleTheorem>), Error> {
    if order == 0 {
        return Ok((expression, Vec::new()));
    }
    let mut differentiator = Differentiator::new(ctx, vec![variable])?;
    let value = strip(ctx, &mut differentiator.definedness, expression)?;
    let value = ctx.force(value)?;
    if ctx.may_be_infinite(value)? {
        // Infinite values have no difference quotients; a value such as
        // `exp(x·(-∞))` needs a limit, which this rule does not take. The
        // sum and product rules also fail where a part may be infinite (a
        // symbol in `ExtendedReals`: `x - x` is not 0 at `x = ∞`).
        return Err(crate::invalid(
            "expression",
            "derivative does not differentiate a value that contains an infinity or a part that may be infinite (such as a symbol in ExtendedReals): take a limit of the finite expression, or declare the symbol in Reals",
        ));
    }
    if let Some(mut dense) = crate::matrices::read(ctx, value)? {
        for entry in dense.entries.iter_mut() {
            let result = differentiator.repeated(*entry, 0, order)?;
            verin_rewriting::unit_hooks::check_calculus(
                ctx,
                *entry,
                variable,
                result,
                -i64::from(order),
            )?;
            *entry = result;
        }
        let guards = differentiator.definedness.guards_for(ctx, &dense.entries)?;
        return Ok((
            guard(ctx, crate::matrices::build(ctx, &dense)?, &guards)?,
            differentiator.cites.unwrap_or_default(),
        ));
    }
    let result = differentiator.repeated(value, 0, order)?;
    verin_rewriting::unit_hooks::check_calculus(ctx, value, variable, result, -i64::from(order))?;
    let guards = differentiator.definedness.guards_for(ctx, &[result])?;
    Ok((
        guard(ctx, result, &guards)?,
        differentiator.cites.unwrap_or_default(),
    ))
}

impl Differentiator<'_, '_> {
    /// The `order`-th derivative of `e` with respect to variable `index`,
    /// without guards (they go to the requirements). The memo stays across
    /// orders: a part shared by two orders (`sin(x)` in `f` and `f′`) has
    /// one derivative.
    pub(crate) fn repeated(&mut self, e: Expr, index: usize, order: u32) -> Result<Expr, Error> {
        let mut current = e;
        for _ in 0..order {
            current = strip(self.ctx, &mut self.definedness, current)?;
            current = self.derivative(current, index)?;
        }
        strip(self.ctx, &mut self.definedness, current)
    }
}

/// `value` with `guards`, if any.
pub(crate) fn guard(ctx: &Ctx<'_>, value: Expr, guards: &[Expr]) -> Result<Expr, Error> {
    if guards.is_empty() {
        Ok(value)
    } else {
        ctx.guarded(value, guards)
    }
}

/// `e` without its guards, which are added to the requirements.
pub(crate) fn strip(ctx: &Ctx<'_>, definedness: &mut Definedness, e: Expr) -> Result<Expr, Error> {
    Ok(match ctx.view(e)? {
        NodeView::Guarded { value, conditions } => {
            definedness.add_conditions(conditions);
            value
        }
        _ => e,
    })
}
