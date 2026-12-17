//! Expressions as Lean terms over `ℂ`, following the rule library's
//! conventions: numbers are casts (`(2 : ℂ)`, `((1/2 : ℚ) : ℂ)`), powers are
//! Mathlib's principal complex power `x ^ (a : ℂ)`, and order is
//! `ComplexOrder`.

use std::collections::BTreeMap;

use cedar_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Mark, NodeView, SymbolId};

pub(crate) fn unsupported(what: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "certificate".into(),
        },
        format!("this certificate has no Lean form yet: {}", what.into()),
    )
}

/// Translates expressions, collecting the variables they use.
pub(crate) struct Terms<'c, 'w> {
    ctx: &'c Ctx<'w>,
    /// Lean name of each symbol met so far, ordered by name for output.
    pub(crate) variables: BTreeMap<String, Expr>,
}

impl<'c, 'w> Terms<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Self {
        Terms {
            ctx,
            variables: BTreeMap::new(),
        }
    }

    fn variable(&mut self, symbol: Expr, id: SymbolId) -> Result<String, Error> {
        let definition = self.ctx.symbol_definition(id)?;
        if definition.fresh.is_some() || definition.name.is_empty() {
            return Err(unsupported("fresh symbols"));
        }
        let mut name = definition.name.to_string();
        for mark in definition
            .decorations
            .over
            .iter()
            .chain(&definition.decorations.under)
        {
            name.push('_');
            name.push_str(mark_name(*mark));
        }
        name.push_str(&"'".repeat(usize::from(definition.decorations.primes)));
        let plain = name.chars().next().is_some_and(|c| c.is_alphabetic())
            && name
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '\'');
        let name = if plain { name } else { format!("«{name}»") };
        self.variables.insert(name.clone(), symbol);
        Ok(name)
    }

    /// A term of type `ℂ`.
    pub(crate) fn value(&mut self, e: Expr) -> Result<String, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(value) => format!("({value} : ℂ)"),
            NodeView::Rational(value) => format!(
                "((({}) / ({}) : ℚ) : ℂ)",
                value.numerator(),
                value.denominator()
            ),
            NodeView::Symbol(id) => self.variable(e, id)?,
            NodeView::Call {
                function,
                arguments,
            } => self.call(function, arguments)?,
            NodeView::Guarded { .. } => return Err(unsupported("a guarded value inside a term")),
            _ => return Err(unsupported("a node other than numbers, symbols, and calls")),
        })
    }

    /// The term for `function(arguments)`, for steps whose input is never
    /// built.
    pub(crate) fn call(
        &mut self,
        function: cedar_kernel::FunctionId,
        arguments: &[Expr],
    ) -> Result<String, Error> {
        let is = |b: BuiltinFunction| function == b.id();
        let joined = |terms: &mut Self, separator: &str, empty: &str| -> Result<String, Error> {
            if arguments.is_empty() {
                return Ok(empty.to_string());
            }
            let parts = arguments
                .iter()
                .map(|&argument| terms.value(argument))
                .collect::<Result<Vec<_>, Error>>()?;
            Ok(format!("({})", parts.join(separator)))
        };
        if is(BuiltinFunction::Add) {
            joined(self, " + ", "(0 : ℂ)")
        } else if is(BuiltinFunction::Multiply) {
            joined(self, " * ", "(1 : ℂ)")
        } else if is(BuiltinFunction::Power) && arguments.len() == 2 {
            let base = self.value(arguments[0])?;
            let exponent = self.value(arguments[1])?;
            Ok(format!("({base} ^ {exponent})"))
        } else {
            let name = self
                .ctx
                .registry()
                .function_descriptor(function)
                .map_or("an unregistered function", |d| d.name.as_str());
            Err(unsupported(format!("the function '{name}'")))
        }
    }

    /// A proposition.
    pub(crate) fn condition(&mut self, e: Expr) -> Result<String, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(e)?
        else {
            return Err(unsupported("a condition that is not a call"));
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(BuiltinFunction::True) {
            return Ok("True".into());
        }
        if is(BuiltinFunction::False) {
            return Ok("False".into());
        }
        let parts = |terms: &mut Self, separator: &str| -> Result<String, Error> {
            let parts = arguments
                .iter()
                .map(|&argument| terms.condition(argument))
                .collect::<Result<Vec<_>, Error>>()?;
            Ok(format!("({})", parts.join(separator)))
        };
        if is(BuiltinFunction::And) {
            return parts(self, " ∧ ");
        }
        if is(BuiltinFunction::Or) {
            return parts(self, " ∨ ");
        }
        if is(BuiltinFunction::Not) && arguments.len() == 1 {
            return Ok(format!("(¬ {})", self.condition(arguments[0])?));
        }
        if is(BuiltinFunction::Implies) && arguments.len() == 2 {
            return parts(self, " → ");
        }
        if arguments.len() != 2 {
            return Err(unsupported("a condition with an unexpected shape"));
        }
        if is(BuiltinFunction::Element) {
            return self.element(arguments[0], arguments[1]);
        }
        let relation = [
            (BuiltinFunction::Equal, "="),
            (BuiltinFunction::NotEqual, "≠"),
            (BuiltinFunction::Less, "<"),
            (BuiltinFunction::LessOrEqual, "≤"),
            (BuiltinFunction::Greater, ">"),
            (BuiltinFunction::GreaterOrEqual, "≥"),
        ]
        .into_iter()
        .find(|(b, _)| is(*b))
        .map(|(_, symbol)| symbol)
        .ok_or_else(|| unsupported("an unknown relation"))?;
        let left = self.value(arguments[0])?;
        let right = self.value(arguments[1])?;
        Ok(format!("({left} {relation} {right})"))
    }

    fn element(&mut self, member: Expr, set: Expr) -> Result<String, Error> {
        let NodeView::Call { function, .. } = self.ctx.view(set)? else {
            return Err(unsupported(
                "membership in a set that is not a standard set",
            ));
        };
        let name = self
            .ctx
            .registry()
            .function_descriptor(function)
            .map(|d| d.name.as_str())
            .unwrap_or_default();
        let member = self.value(member)?;
        Ok(match name {
            "Complexes" => "True".into(),
            "Reals" => format!("({member}.im = 0)"),
            "Rationals" => format!("(∃ q : ℚ, {member} = (q : ℂ))"),
            "Integers" => format!("(∃ n : ℤ, {member} = (n : ℂ))"),
            "Naturals" => format!("(∃ n : ℕ, {member} = (n : ℂ))"),
            "PositiveReals" => format!("(0 < {member})"),
            "NonnegativeReals" => format!("(0 ≤ {member})"),
            "NegativeReals" => format!("({member} < 0)"),
            "NonpositiveReals" => format!("({member} ≤ 0)"),
            _ => return Err(unsupported(format!("membership in '{name}'"))),
        })
    }
}

fn mark_name(mark: Mark) -> &'static str {
    match mark {
        Mark::Hat => "hat",
        Mark::Bar => "bar",
        Mark::Tilde => "tilde",
        Mark::Dot => "dot",
        Mark::DoubleDot => "double_dot",
        Mark::Arrow => "arrow",
        Mark::Check => "check",
        Mark::Breve => "breve",
        Mark::Ring => "ring",
        Mark::Line => "line",
    }
}
