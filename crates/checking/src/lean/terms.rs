//! Expressions as Lean terms over `ℂ`, following the rule library's
//! conventions: numbers are typed (`(2 : ℂ)`, `(1 / 2 : ℂ)`), powers are
//! Mathlib's principal complex power `x ^ (a : ℂ)`, and order is
//! `ComplexOrder`. Real binders and functions are cast into ℂ when used
//! as complex values.

use verin_lean::translation::{
    self as model, Arithmetic, Ast, Atom, Condition, Connective, Domain, Function, Items, Kind,
    Relation, Sort,
};

use std::collections::BTreeMap;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, ErrorKind, Expr, FactBits, IdMap, Mark, NodeView, StandardDomain,
    SymbolId,
};

pub(crate) fn unsupported(what: impl Into<String>) -> Error {
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "certificate".into(),
        },
        format!("this certificate has no Lean form yet: {}", what.into()),
    )
}

/// Requires that `e` may stand for a complex number in a theorem: a symbol
/// proved to be a finite scalar. Every symbol that becomes a parameter, or
/// an indeterminate of a polynomial ring, must pass here. A theorem about
/// all complex numbers says nothing of an infinity (at `c = ∞`,
/// `(x + 1)*c - c` is not `c*x`), a vector, or a function.
pub(super) fn require_parameter(ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
    if !matches!(ctx.view(e)?, NodeView::Symbol(_)) {
        return Err(unsupported("expected a symbol"));
    }
    if !crate::scalars::finite_symbol(ctx, e)? {
        return Err(unsupported("symbols not proved to be finite scalars"));
    }
    Ok(())
}

/// Requires that `e` may be the variable of a limit or a series, or the
/// unknown of a polynomial: a scalar symbol. It may be declared in an
/// extended set, as the theorem takes only finite values of it.
pub(super) fn require_scalar_variable(ctx: &Ctx<'_>, e: Expr) -> Result<(), Error> {
    if !matches!(ctx.view(e)?, NodeView::Symbol(_)) {
        return Err(unsupported("expected a symbol"));
    }
    let facts = ctx.stored_facts(e)?;
    if facts.domain.shape.is_some() || !facts.bits.contains(FactBits::SCALAR) {
        return Err(unsupported("variables not proved to be scalars"));
    }
    Ok(())
}

/// Translates expressions, collecting the variables they use.
pub(crate) struct Terms<'c, 'w> {
    ctx: &'c Ctx<'w>,
    /// Lean name of each symbol met so far, ordered by name for output.
    pub(crate) variables: BTreeMap<String, Expr>,
    names: IdMap<Expr, String>,
    atoms: crate::scalars::AtomTable,
    nodes: usize,
    remaining: usize,
}

impl<'c, 'w> Terms<'c, 'w> {
    pub(crate) fn new(ctx: &'c Ctx<'w>) -> Self {
        Terms {
            ctx,
            variables: BTreeMap::new(),
            names: IdMap::default(),
            atoms: crate::scalars::AtomTable::default(),
            nodes: 0,
            remaining: 1_000_000,
        }
    }

    fn variable(&mut self, symbol: Expr, id: SymbolId) -> Result<String, Error> {
        require_parameter(self.ctx, symbol)?;
        if let Some(name) = self.names.get(&symbol) {
            return Ok(name.clone());
        }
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
        // Only names that are plain Lean identifiers and cannot capture
        // anything the script refers to; others are numbered.
        if !is_safe_name(&name) || self.variables.contains_key(&name) {
            name = format!("verin_symbol_{}", self.variables.len() + 1);
        }
        self.variables.insert(name.clone(), symbol);
        self.names.insert(symbol, name.clone());
        Ok(name)
    }

    /// Reserve locally bound unknowns before printing an equation. The
    /// reserved prefix cannot be captured by a user-supplied name.
    pub(super) fn local(&mut self, e: Expr, i: usize) -> Result<String, Error> {
        if !matches!(self.ctx.view(e)?, NodeView::Symbol(_)) || self.names.contains_key(&e) {
            return Err(unsupported("expected distinct solution variables"));
        }
        require_parameter(self.ctx, e)?;
        let name = format!("verin_unknown_{i}");
        self.names.insert(e, name.clone());
        Ok(name)
    }
    pub(super) fn release(&mut self, e: Expr) {
        self.names.remove(&e);
    }

    /// The term of `e` with `value` in place of the unknown `unknown`.
    pub(super) fn term_at(&mut self, e: Expr, unknown: Expr, value: &str) -> Result<String, Error> {
        let outside = self.names.remove(&unknown);
        let name = self.local(unknown, 0)?;
        let side = self.side(e);
        self.release(unknown);
        if let Some(outside) = outside {
            self.names.insert(unknown, outside);
        }
        Ok(side?.term.replace(&name, value))
    }

    pub(crate) fn real_symbol(&self, symbol: Expr) -> Result<bool, Error> {
        Ok(self
            .ctx
            .stored_facts(symbol)?
            .domain
            .standard
            .contains(StandardDomain::REALS)
            && !self
                .names
                .get(&symbol)
                .is_some_and(|name| name.starts_with("verin_unknown_")))
    }

    // Translation materializes owned trees. A domain premise repeats its
    // operands in full, so a tower of variable powers has quadratic output.
    fn charge(&mut self, parts: usize) -> Result<(), Error> {
        self.remaining = self.remaining.checked_sub(parts).ok_or_else(|| {
            unsupported("the expanded Lean term and domain obligations exceed 1000000 parts")
        })?;
        Ok(())
    }

    fn tree(&mut self, expr: Expr) -> Result<model::Expr, Error> {
        self.charge(1)?;
        self.nodes += 1;
        if self.nodes.is_multiple_of(256) {
            self.ctx.check()?;
        }
        let kind = match self.ctx.view(expr)? {
            NodeView::Integer(n) => Kind::Literal(self.atoms.intern(expr), n.is_negative()),
            NodeView::Rational(q) => {
                Kind::Literal(self.atoms.intern(expr), q.numerator().is_negative())
            }
            NodeView::Symbol(_) => {
                require_parameter(self.ctx, expr)?;
                Kind::Variable(
                    self.atoms.intern(expr),
                    if self.real_symbol(expr)? {
                        Sort::Real
                    } else {
                        Sort::Complex
                    },
                )
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call_tree(function, arguments)?.kind,
            NodeView::Guarded { .. } => return Err(unsupported("a guarded value inside a term")),
            _ => return Err(unsupported("a node other than numbers, symbols, and calls")),
        };
        Ok(model::Expr { kind })
    }

    fn call_tree(
        &mut self,
        function: verin_kernel::FunctionId,
        args: &[Expr],
    ) -> Result<model::Expr, Error> {
        let is = |b: BuiltinFunction| function == b.id();
        let kind = if is(BuiltinFunction::Add) || is(BuiltinFunction::Multiply) {
            let op = if is(BuiltinFunction::Add) {
                Arithmetic::Sum
            } else {
                Arithmetic::Product
            };
            Kind::Arithmetic(op, items(args, &mut |e| self.tree(e))?)
        } else if is(BuiltinFunction::Power)
            && let &[base, exponent] = args
        {
            let start = self.nodes;
            let base = Box::new(self.tree(base)?);
            let after_base = self.nodes;
            let exponent = Box::new(self.tree(exponent)?);
            match exponent.kind {
                Kind::Literal(_, false) => {}
                Kind::Literal(_, true) => self.charge(after_base - start)?,
                _ => self.charge(self.nodes - start)?,
            }
            Kind::Power(base, exponent)
        } else if let &[arg] = args
            && let Some(fun) = self.function(function)
        {
            let start = self.nodes;
            let arg = Box::new(self.tree(arg)?);
            if matches!(fun, Function::Log | Function::Tan) {
                self.charge(self.nodes - start)?;
            }
            Kind::Apply(fun, arg)
        } else {
            let name = self
                .ctx
                .registry()
                .function_descriptor(function)
                .map_or("an unregistered function", |d| d.name.as_str());
            return Err(unsupported(format!("the function '{name}'")));
        };
        Ok(model::Expr { kind })
    }

    fn function(&self, id: verin_kernel::FunctionId) -> Option<Function> {
        use BuiltinFunction as B;
        [
            (B::Sin, Function::Sin),
            (B::Cos, Function::Cos),
            (B::Exp, Function::Exp),
            (B::Log, Function::Log),
            (B::Tan, Function::Tan),
            (B::Magnitude, Function::Magnitude),
        ]
        .into_iter()
        .find_map(|(b, f)| (id == b.id()).then_some(f))
        .or_else(|| {
            [("sinh", Function::Sinh), ("cosh", Function::Cosh)]
                .into_iter()
                .find_map(|(name, f)| (self.ctx.registry().function(name) == Some(id)).then_some(f))
        })
    }

    fn condition_tree(&mut self, expr: Expr, direct_guard: bool) -> Result<Condition, Error> {
        use BuiltinFunction as B;
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(expr)?
        else {
            return Err(unsupported("a condition that is not a call"));
        };
        let is = |b: BuiltinFunction| function == b.id();
        if is(B::True) || is(B::False) {
            return Ok(Condition::Truth(is(B::True)));
        }
        let connective = if is(B::And) {
            Some(Connective::And)
        } else if is(B::Or) {
            Some(Connective::Or)
        } else if is(B::Implies) && arguments.len() == 2 {
            Some(Connective::Implies)
        } else {
            None
        };
        if let Some(op) = connective {
            return Ok(Condition::Connect(
                op,
                items(arguments, &mut |e| self.condition_tree(e, false))?,
            ));
        }
        if is(B::Not)
            && let &[e] = arguments
        {
            return Ok(Condition::Not(Box::new(self.condition_tree(e, false)?)));
        }
        let &[left, right] = arguments else {
            return Err(unsupported("a condition with an unexpected shape"));
        };
        if is(B::Element) {
            let domain = self.domain(right)?;
            return Ok(Condition::Member(self.tree(left)?, domain));
        }
        let rel = [
            (B::Equal, Relation::Equal),
            (B::NotEqual, Relation::NotEqual),
            (B::Less, Relation::Less),
            (B::LessOrEqual, Relation::LessEqual),
            (B::Greater, Relation::Greater),
            (B::GreaterOrEqual, Relation::GreaterEqual),
        ]
        .into_iter()
        .find_map(|(b, rel)| is(b).then_some(rel))
        .ok_or_else(|| unsupported("an unknown relation"))?;
        // Complex.lt_def and le_def require equal imaginary parts. Thus a
        // direct guard against a rational bound already requires a real
        // value. This does not hold for its negation or an else branch.
        if !matches!(rel, Relation::Equal | Relation::NotEqual)
            && !(direct_guard && (self.literal_bound(left)? || self.literal_bound(right)?))
        {
            self.require_ordered(arguments)?;
        }
        Ok(Condition::Compare(rel, self.tree(left)?, self.tree(right)?))
    }

    /// The standard set `expr` names; any other set has no Lean form.
    pub(super) fn domain(&self, expr: Expr) -> Result<Domain, Error> {
        let NodeView::Call { function, .. } = self.ctx.view(expr)? else {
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
        Ok(match name {
            "Complexes" => Domain::Complexes,
            "Reals" => Domain::Reals,
            "Rationals" => Domain::Rationals,
            "Integers" => Domain::Integers,
            "Naturals" => Domain::Naturals,
            "PositiveReals" => Domain::PositiveReals,
            "NonnegativeReals" => Domain::NonnegativeReals,
            "NegativeReals" => Domain::NegativeReals,
            "NonpositiveReals" => Domain::NonpositiveReals,
            _ => return Err(unsupported(format!("membership in '{name}'"))),
        })
    }

    fn render(&mut self, ast: &Ast) -> Result<String, Error> {
        model::print(ast, &mut |id| {
            let expr = self.atoms.handle(id);
            Ok(match self.ctx.view(expr)? {
                NodeView::Integer(n) => Atom::Integer(n.to_string()),
                NodeView::Rational(q) => {
                    Atom::Rational(q.numerator().to_string(), q.denominator().to_string())
                }
                NodeView::Symbol(id) => Atom::Name(self.variable(expr, id)?),
                _ => unreachable!("atom IDs are assigned only to names or literals"),
            })
        })
    }

    pub(crate) fn condition(&mut self, expr: Expr) -> Result<String, Error> {
        self.render_condition(expr, true)
    }

    fn literal_bound(&self, e: Expr) -> Result<bool, Error> {
        Ok(matches!(
            self.ctx.view(e)?,
            NodeView::Integer(_) | NodeView::Rational(_)
        ))
    }

    fn render_condition(&mut self, expr: Expr, direct_guard: bool) -> Result<String, Error> {
        let tree = self.condition_tree(expr, direct_guard)?;
        self.render(&model::condition(&tree).ok_or_else(partial_guard)?)
    }

    pub(crate) fn side(&mut self, expr: Expr) -> Result<super::statement::Side, Error> {
        let (value, guards) = match self.ctx.view(expr)? {
            NodeView::Guarded { value, conditions } => (value, conditions),
            _ => (expr, &[][..]),
        };
        if let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(value)?
            && function == BuiltinFunction::Piecewise.id()
        {
            let mut side = self.piecewise_side(arguments)?;
            for &guard in guards {
                super::statement::push(&mut side.defined, self.condition(guard)?);
            }
            return Ok(side);
        }
        let guards = items(guards, &mut |e| self.condition_tree(e, true))?;
        let tree = self.tree(value)?;
        self.render_side(
            model::translate(&tree, &guards).ok_or_else(partial_guard)?,
            false,
        )
    }

    /// Both the value and its domain follow the first true branch. In
    /// particular the test's own domain is required before choosing *either*
    /// branch, and an unreachable arm contributes no domain restriction.
    fn piecewise_side(&mut self, args: &[Expr]) -> Result<super::statement::Side, Error> {
        use super::statement::{Side, conjunction};
        if args.is_empty() || !args.len().is_multiple_of(2) {
            return Err(unsupported("a malformed piecewise value"));
        }
        let mut rest = Side {
            term: "(0 : ℂ)".into(), // arbitrary outside the domain
            defined: vec!["False".into()],
            uses_power_defined: false,
        };
        for &[value, condition] in args.as_chunks::<2>().0.iter().rev() {
            let value = self.side(value)?;
            let (test, mut defined, uses_power_defined) = self.branch_condition(condition)?;
            rest = match test.as_str() {
                "True" | "False" => {
                    let selected = if test == "True" { value } else { rest };
                    for condition in selected.defined {
                        super::statement::push(&mut defined, condition);
                    }
                    Side {
                        term: selected.term,
                        defined,
                        uses_power_defined: selected.uses_power_defined || uses_power_defined,
                    }
                }
                _ => {
                    defined.push(format!(
                        "(if {test} then {} else {})",
                        conjunction(&value.defined),
                        conjunction(&rest.defined)
                    ));
                    Side {
                        term: format!("(if {test} then {} else {})", value.term, rest.term),
                        defined,
                        uses_power_defined: value.uses_power_defined
                            || rest.uses_power_defined
                            || uses_power_defined,
                    }
                }
            };
        }
        Ok(rest)
    }

    // ComplexOrder makes incomparable values compare false. Negation or
    // an else arm would turn that lack of a decision into a positive claim.
    fn require_ordered(&self, arguments: &[Expr]) -> Result<(), Error> {
        for &argument in arguments {
            let domain = &self.ctx.stored_facts(argument)?.domain;
            if domain.shape.is_some() || !domain.standard.contains(StandardDomain::REALS) {
                return Err(unsupported("an order test needs real operands"));
            }
        }
        Ok(())
    }

    /// Ordinary guards must be total in the Lean translator. A piecewise
    /// comparison may instead be partial: keep its operands' domains apart
    /// from the proposition tested, so undefined never means false.
    fn branch_condition(&mut self, condition: Expr) -> Result<(String, Vec<String>, bool), Error> {
        match self.render_condition(condition, false) {
            Ok(test) => return Ok((test, Vec::new(), false)),
            Err(error) if matches!(error.kind, ErrorKind::InvalidArgument { .. }) => {}
            Err(error) => return Err(error),
        }
        use BuiltinFunction as B;
        let NodeView::Call {
            function,
            arguments: &[left, right],
        } = self.ctx.view(condition)?
        else {
            return Err(partial_guard());
        };
        let relation = [
            (B::Equal, "="),
            (B::NotEqual, "≠"),
            (B::Less, "<"),
            (B::LessOrEqual, "≤"),
            (B::Greater, ">"),
            (B::GreaterOrEqual, "≥"),
        ]
        .into_iter()
        .find_map(|(b, rel)| (function == b.id()).then_some(rel))
        .ok_or_else(partial_guard)?;
        if function != B::Equal.id() && function != B::NotEqual.id() {
            self.require_ordered(&[left, right])?;
        }
        let mut left = self.side(left)?;
        let right = self.side(right)?;
        for condition in right.defined {
            super::statement::push(&mut left.defined, condition);
        }
        let test = match (left.term == right.term, relation) {
            (true, "=") => "True".into(),
            (true, "≠") => "False".into(),
            _ => format!("({} {relation} {})", left.term, right.term),
        };
        Ok((
            test,
            left.defined,
            left.uses_power_defined || right.uses_power_defined,
        ))
    }

    pub(super) fn call_side(
        &mut self,
        function: verin_kernel::FunctionId,
        args: &[Expr],
    ) -> Result<super::statement::Side, Error> {
        // Raw rewrite-step inputs are not constructed (which could apply
        // the rewrite before we can state it).
        let tree = self.call_tree(function, args)?;
        self.render_side(
            model::translate(&tree, &Items::Empty).expect("no explicit guards"),
            true,
        )
    }

    fn render_side(
        &mut self,
        translated: model::Translated,
        call_first: bool,
    ) -> Result<super::statement::Side, Error> {
        // Preserve the legacy traversal order for allocating printed names:
        // ordinary sides visit obligations first; raw step calls visit the value first.
        let first = if call_first {
            Some(self.render(&translated.value)?)
        } else {
            None
        };
        let mut defined = Vec::new();
        let mut uses_power_defined = false;
        model::each(&translated.defined, &mut |prop| {
            uses_power_defined |= matches!(prop, Ast::PowerDefined(..));
            super::statement::push(&mut defined, self.render(prop)?);
            Ok::<_, Error>(())
        })?;
        let term = match first {
            Some(term) => term,
            None => self.render(&translated.value)?,
        };
        Ok(super::statement::Side {
            term,
            defined,
            uses_power_defined,
        })
    }
}

fn partial_guard() -> Error {
    unsupported("a guard with a partial operand")
}

fn items<T>(
    input: &[Expr],
    build: &mut impl FnMut(Expr) -> Result<T, Error>,
) -> Result<Items<T>, Error> {
    Ok(match input {
        [] => Items::Empty,
        &[expr] => Items::One(Box::new(build(expr)?)),
        _ => {
            let (left, right) = input.split_at(input.len() / 2);
            Items::Pair(
                Box::new(items(left, build)?),
                Box::new(items(right, build)?),
            )
        }
    })
}

/// Lean keywords and the names generated scripts refer to.
const RESERVED: &[&str] = &[
    "at",
    "by",
    "calc",
    "catch",
    "class",
    "def",
    "do",
    "else",
    "end",
    "exists",
    "for",
    "forall",
    "from",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "instance",
    "let",
    "match",
    "mut",
    "namespace",
    "obtain",
    "open",
    "Prop",
    "return",
    "section",
    "show",
    "Sort",
    "sorry",
    "structure",
    "suffices",
    "then",
    "theorem",
    "this",
    "try",
    "Type",
    "universe",
    "variable",
    "where",
    "with",
    "Verin",
    "VerinCertificate",
    "Complex",
    "Real",
    "Nat",
    "Int",
    "Rat",
    "True",
    "False",
];

/// Whether `name` can be a Lean binder as written: ASCII letters, digits,
/// `_`, primes, and Greek letters Lean treats as letters, starting with a
/// letter; not reserved, and not in the `verin_` namespace of the
/// script's own names.
fn is_safe_name(name: &str) -> bool {
    let greek = |c: char| {
        (('α'..='ω').contains(&c) && c != 'λ') || (('Α'..='Ω').contains(&c) && c != 'Π' && c != 'Σ')
    };
    let letter = |c: char| c.is_ascii_alphabetic() || greek(c);
    name.chars().next().is_some_and(letter)
        && name
            .chars()
            .all(|c| letter(c) || c.is_ascii_digit() || c == '_' || c == '\'')
        && !RESERVED.contains(&name)
        && !name.starts_with("verin_")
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
