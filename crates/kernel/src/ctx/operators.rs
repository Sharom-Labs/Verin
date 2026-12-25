//! Function-to-function maps. A formula is an ordinary unary lambda,
//! with its first slot standing for the input function.

use crate::node::Node;
use crate::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, Facts, NodeView, Truth};

fn invalid(parameter: &str, message: &str) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: parameter.into(),
        },
        message,
    )
}

impl Ctx<'_> {
    /// Constructs an operator from a unary function-valued formula. Named
    /// operators retain their identity in the workspace; a second formula
    /// for the same name raises `NameConflict`.
    #[doc(hidden)]
    pub fn build_operator(&self, name: Option<&str>, formula: Expr) -> Result<Expr, Error> {
        if !matches!(self.view(formula)?, NodeView::Lambda { arity: 1, .. }) {
            return Err(invalid(
                "f",
                "an operator formula is a unary lambda from functions to functions",
            ));
        }
        self.restore_operator(name, formula)
    }

    /// Rebuilds a formula (a unary lambda or the sequence of lambdas in a
    /// composition) from a storage format or a workspace transfer.
    #[doc(hidden)]
    pub fn restore_operator(&self, name: Option<&str>, formula: Expr) -> Result<Expr, Error> {
        if name.is_some_and(str::is_empty) {
            return Err(invalid("name", "an operator name cannot be empty"));
        }
        if self.facts(formula)?.bits.contains(FactBits::HAS_PENDING) {
            return Err(invalid(
                "f",
                "force deferred computations before using them in an operator formula",
            ));
        }
        let steps = self.operator_steps(&formula)?;
        if steps.is_empty() || (name.is_some() && steps.len() != 1) {
            return Err(invalid("f", "an operator needs a nonempty formula"));
        }
        for &step in steps {
            if !matches!(self.view(step)?, NodeView::Lambda { arity: 1, .. }) {
                return Err(invalid("f", "every operator step must be a unary lambda"));
            }
        }
        let operator = self.intern(
            Node::Operator {
                name: name.map(Into::into),
                formula,
            },
            true,
            |ctx, node| {
                let mut facts = Facts::default();
                facts.bits.0 |= ctx.contained_bits(node.children())?;
                Ok(facts)
            },
        )?;
        if let Some(name) = name {
            self.store().name_operator(name, operator)?;
        }
        Ok(operator)
    }

    /// `left * right`: first apply `right`, then `left`.
    #[doc(hidden)]
    pub fn compose_operators(&self, left: Expr, right: Expr) -> Result<Expr, Error> {
        let formula = |e| match self.view(e)? {
            NodeView::Operator { formula, .. } => Ok(formula),
            _ => Err(invalid("operators", "composition takes two operators")),
        };
        let right = formula(right)?;
        let left = formula(left)?;
        // Keep the steps rather than beta-reducing them: even a left map
        // that ignores its input must not hide a failure in the right map.
        let mut steps = self.operator_steps(&right)?.to_vec();
        steps.extend_from_slice(self.operator_steps(&left)?);
        self.restore_operator(
            None,
            self.construct_builtin(BuiltinFunction::Tuple, &steps)?,
        )
    }

    fn operator_steps<'a>(&'a self, formula: &'a Expr) -> Result<&'a [Expr], Error> {
        match self.view(*formula)? {
            NodeView::Lambda { arity: 1, .. } => Ok(std::slice::from_ref(formula)),
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Tuple.id() => Ok(arguments),
            _ => Err(invalid(
                "f",
                "an operator formula is a unary lambda from functions to functions",
            )),
        }
    }

    /// Decides linearity where the formula supplies a proof: identity and
    /// compositions of partial derivatives are linear on their domains.
    /// Unknown is not evidence of linearity.
    #[doc(hidden)]
    pub fn operator_linearity(&self, operator: Expr) -> Result<Truth, Error> {
        let formula = match self.view(operator)? {
            NodeView::Operator { formula, .. } => formula,
            NodeView::Guarded { value, .. }
                if matches!(self.view(value)?, NodeView::Operator { .. }) =>
            {
                return Ok(Truth::Unknown);
            }
            _ => return Err(invalid("operator", "linearity takes an operator")),
        };
        let steps = self.operator_steps(&formula)?;
        if let [step] = steps {
            return self.linear_step(*step);
        }
        for &step in steps {
            if self.linear_step(step)? != Truth::True {
                return Ok(Truth::Unknown);
            }
        }
        Ok(Truth::True)
    }

    fn linear_step(&self, formula: Expr) -> Result<Truth, Error> {
        let NodeView::Lambda { mut body, .. } = self.view(formula)? else {
            unreachable!()
        };
        let mut differentiated = false;
        loop {
            match self.view(body)? {
                NodeView::Slot(0) => return Ok(Truth::True),
                NodeView::Call {
                    function,
                    arguments: [inner, index],
                } if Some(function) == self.registry().function("derivative_of")
                    && matches!(self.view(*index)?, NodeView::Integer(index) if !index.is_negative() && !index.is_zero()) =>
                {
                    differentiated = true;
                    body = *inner
                }
                NodeView::Lambda { body, .. } => {
                    return Ok(match self.view(body)? {
                        NodeView::Integer(n) if n.is_zero() => Truth::True,
                        NodeView::Integer(_) | NodeView::Rational(_) if !differentiated => {
                            Truth::False
                        }
                        _ => Truth::Unknown,
                    });
                }
                _ => return Ok(Truth::Unknown),
            }
        }
    }

    pub(super) fn apply_operator(
        &self,
        formula: Expr,
        arguments: &[Expr],
        calls: u32,
    ) -> Result<Expr, Error> {
        let [input] = arguments else {
            return Err(invalid("arguments", "an operator takes one function"));
        };
        if !self.function_like(*input)? {
            return Err(invalid(
                "arguments",
                "an operator takes a function, not a function call or a scalar",
            ));
        }
        let mut output = *input;
        for &step in self.operator_steps(&formula)? {
            self.check()?;
            output = self.apply_nested(step, &[output], calls)?;
            if !self.function_like(output)? {
                return Err(invalid(
                    "f",
                    "the operator formula did not return a function",
                ));
            }
        }
        Ok(output)
    }

    fn function_like(&self, mut e: Expr) -> Result<bool, Error> {
        loop {
            match self.view(e)? {
                NodeView::Function(_) | NodeView::Lambda { .. } | NodeView::Operator { .. } => {
                    return Ok(true);
                }
                NodeView::Guarded { value, .. } => e = value,
                NodeView::Call {
                    function,
                    arguments: [head, _],
                } if Some(function) == self.registry().function("derivative_of") => e = *head,
                _ => {
                    let Some(domain) = self.facts(e)?.domain.custom else {
                        return Ok(false);
                    };
                    return Ok(matches!(self.view(domain)?, NodeView::Call { function, .. }
                        if Some(function) == self.registry().function("Functions")));
                }
            }
        }
    }
}
