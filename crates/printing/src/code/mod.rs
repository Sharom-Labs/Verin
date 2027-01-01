//! The code form: exact, readable Python, such as `sin(x)**2/(x + 1)` and
//! `Integer(1).assume(x.not_equal_to(0))`. `eval` of the text, with the
//! user's names in scope, rebuilds the expression.
//!
//! Python would compute `1/2` as a float, so a fraction made only of
//! integers is written `Rational(1, 2)`, and an expression made only of
//! numbers starts with `Integer(n)` so Python never computes it with ints.

pub(crate) mod name;
pub(crate) mod script;
mod special;

use verin_kernel::{
    BuiltinFunction, Ctx, Error, Expr, FunctionId, IdSet, Integer, NodeView, SymbolId,
};

use crate::numbers::{small, write_integer, write_unsigned};
use crate::numeric_value::{self, Number};
use crate::operators::{Operator, Relation, classify};
use crate::rings::Place;
use crate::structure::{
    Scratch, is_negative_term, is_reciprocal, number_sign, order_terms, resolve, split_product,
};
use crate::units;

/// Python's binding strengths, loosest first.
mod level {
    pub(super) const OR: u8 = 1;
    pub(super) const AND: u8 = 2;
    pub(super) const SUM: u8 = 3;
    pub(super) const PRODUCT: u8 = 4;
    /// `-x` and `~c`.
    pub(super) const UNARY: u8 = 5;
    pub(super) const POWER: u8 = 6;
    /// Names, literals, calls, and method calls.
    pub(super) const PRIMARY: u8 = 7;
}

/// Python refuses decimal literals beyond a length (4,300 digits unless the
/// program changed it), but reads hexadecimal ones of any length.
const DECIMAL_BITS: u64 = 13_000;

/// An integer, or its magnitude, as a literal that Python reads back.
fn write_literal(out: &mut String, value: &Integer, absolute: bool) {
    use std::fmt::Write as _;
    if value.bit_length() <= DECIMAL_BITS {
        write_integer(out, value, absolute);
        return;
    }
    if value.is_negative() && !absolute {
        out.push('-');
    }
    out.push_str("0x");
    for (index, limb) in value.magnitude_limbs().iter().rev().enumerate() {
        if index == 0 {
            write!(out, "{limb:x}").unwrap();
        } else {
            write!(out, "{limb:016x}").unwrap();
        }
    }
}

pub(crate) fn write(ctx: &Ctx<'_>, e: Expr, out: &mut String) -> Result<(), Error> {
    let mut printer = Printer {
        ctx,
        out,
        scratch: Scratch::default(),
        scope: crate::bound::Scope::new(e),
        units: units::anywhere(ctx, e)?,
        wrap_integer: false,
        operator_parameter: None,
    };
    printer.wrap_integer = printer.is_numeric(e)?;
    printer.expression(e, level::OR)
}

struct Printer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    out: &'c mut String,
    scratch: Scratch,
    scope: crate::bound::Scope<'w>,
    /// Whether the printed expression holds units at all.
    units: bool,
    /// Write the next integer as `Integer(n)`, if nothing else comes first.
    wrap_integer: bool,
    operator_parameter: Option<String>,
}

/// Pick a binder that cannot capture any symbol or head printed by the
/// formula. Prefix extension keeps the usual spelling short and predictable.
fn operator_parameter(ctx: &Ctx<'_>, body: Expr) -> Result<String, Error> {
    const BASE: &str = "_operator_input";
    let mut length = BASE.len();
    let mut avoid = |name: &str| {
        if let Some(suffix) = name.strip_prefix(BASE)
            && suffix.bytes().all(|byte| byte == b'_')
        {
            length = length.max(name.len() + 1);
        }
    };
    let mut stack = vec![body];
    let mut seen = IdSet::default();
    while let Some(e) = stack.pop() {
        let e = ctx.force(e)?;
        if !seen.insert(e) {
            continue;
        }
        ctx.check()?;
        match ctx.view(e)? {
            NodeView::Symbol(id) => avoid(ctx.symbol_definition(id)?.name),
            NodeView::Function(id) => avoid(&name::descriptor(ctx, id)?.name),
            NodeView::Call {
                function,
                arguments,
            } => {
                avoid(&name::descriptor(ctx, function)?.name);
                stack.extend_from_slice(arguments);
            }
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                stack.push(body)
            }
            _ => {}
        }
    }
    Ok(format!("{BASE}{}", "_".repeat(length - BASE.len())))
}

impl<'w> Printer<'_, 'w> {
    fn expression(&mut self, e: Expr, required: u8) -> Result<(), Error> {
        self.scope.visit(self.ctx)?;
        let (e, view) = resolve(self.ctx, e, false)?;
        if self.level(&view)? < required {
            self.out.push('(');
            self.node(e, view)?;
            self.out.push(')');
            Ok(())
        } else {
            self.node(e, view)
        }
    }

    /// A value a method is called on: `Integer(1).assume(...)`, `(x + 1).equal_to(y)`.
    fn receiver(&mut self, e: Expr) -> Result<(), Error> {
        self.wrap_integer = self.is_numeric(e)?;
        self.expression(e, level::PRIMARY)
    }

    /// True when `e` prints with Python int literals only, so Python would
    /// compute it with its own ints and floats: integers, and sums,
    /// products, and integer powers of them. A rational prints as
    /// `Rational(p, q)` (an expression), except as a product's coefficient,
    /// where it prints as `p` and `/q`.
    fn is_numeric(&self, e: Expr) -> Result<bool, Error> {
        let (_, view) = resolve(self.ctx, e, false)?;
        Ok(match view {
            NodeView::Integer(_) => true,
            NodeView::Call {
                function,
                arguments,
            } => match (classify(function), arguments) {
                (Operator::Add, _) => self.all_numeric(arguments)?,
                (Operator::Multiply, [first, rest @ ..]) => {
                    let (_, first_view) = resolve(self.ctx, *first, false)?;
                    (number_sign(&first_view).is_some() || self.is_numeric(*first)?)
                        && self.all_numeric(rest)?
                }
                (Operator::Power, [base, exponent]) => {
                    let (_, exponent_view) = resolve(self.ctx, *exponent, false)?;
                    matches!(exponent_view, NodeView::Integer(_)) && self.is_numeric(*base)?
                }
                _ => false,
            },
            _ => false,
        })
    }

    fn all_numeric(&self, items: &[Expr]) -> Result<bool, Error> {
        for &item in items {
            if !self.is_numeric(item)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn level(&self, view: &NodeView<'w>) -> Result<u8, Error> {
        Ok(match view {
            // `-5` is a unary minus, but `Integer(-5)` is a call.
            NodeView::Integer(_) => match number_sign(view) {
                Some(true) if !self.wrap_integer => level::UNARY,
                _ => level::PRIMARY,
            },
            NodeView::Call { function, .. }
                if *function == BuiltinFunction::NegativeInfinity.id() =>
            {
                level::UNARY
            }
            NodeView::Call { function, .. } => match classify(*function) {
                Operator::Add => level::SUM,
                Operator::Multiply => level::PRODUCT,
                Operator::Power if is_reciprocal(self.ctx, view, false)? => level::PRODUCT,
                Operator::Power => level::POWER,
                Operator::And => level::AND,
                Operator::Or => level::OR,
                Operator::Not => level::UNARY,
                _ => level::PRIMARY,
            },
            _ => level::PRIMARY,
        })
    }

    fn integer(&mut self, value: &Integer, absolute: bool) {
        if std::mem::take(&mut self.wrap_integer) {
            self.out.push_str("Integer(");
            write_literal(self.out, value, absolute);
            self.out.push(')');
        } else {
            write_literal(self.out, value, absolute);
        }
    }

    fn node(&mut self, e: Expr, view: NodeView<'w>) -> Result<(), Error> {
        let numeric_node = matches!(view, NodeView::Call { function, .. }
            if matches!(classify(function), Operator::Add | Operator::Multiply | Operator::Power));
        if numeric_node {
            // Each numbers-only subexpression starts with an `Integer`.
            if !self.wrap_integer {
                self.wrap_integer = self.is_numeric(e)?;
            }
        } else if !matches!(view, NodeView::Integer(_)) {
            self.wrap_integer = false;
        }
        match view {
            NodeView::Integer(value) => self.integer(value, false),
            NodeView::Rational(value) => {
                self.out.push_str("Rational(");
                write_literal(self.out, value.numerator(), false);
                self.out.push_str(", ");
                write_literal(self.out, value.denominator(), false);
                self.out.push(')');
            }
            NodeView::Symbol(id) => self.symbol(e, id)?,
            NodeView::Function(id) => name::write_function(self.ctx, id, self.out)?,
            NodeView::Slot(0) if self.operator_parameter.is_some() => {
                self.out
                    .push_str(self.operator_parameter.as_deref().unwrap());
            }
            NodeView::Slot(index) => {
                self.out.push_str("Slot(");
                crate::numbers::write_unsigned(self.out, u64::from(index));
                self.out.push(')');
            }
            NodeView::Lambda { .. } => {
                if let Some(table) = verin_rewriting::table_parts(self.ctx, e)? {
                    return self.table(table);
                }
                self.inert(e)?;
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments)?,
            NodeView::Apply { head, arguments } => {
                self.expression(head, level::PRIMARY)?;
                self.arguments(arguments)?;
            }
            NodeView::Guarded { value, conditions } => {
                self.receiver(value)?;
                for &condition in conditions {
                    self.out.push_str(".assume(");
                    self.expression(condition, level::OR)?;
                    self.out.push(')');
                }
            }
            NodeView::Operator { name, formula } => {
                if let NodeView::Call {
                    function,
                    arguments,
                } = self.ctx.view(formula)?
                    && function == BuiltinFunction::Tuple.id()
                {
                    self.out.push('(');
                    for (i, &step) in arguments.iter().rev().enumerate() {
                        if i > 0 {
                            self.out.push_str(" * ");
                        }
                        self.operator_formula(None, step)?;
                    }
                    self.out.push(')');
                } else {
                    self.operator_formula(name, formula)?;
                }
            }
            NodeView::Pending(_) => unreachable!("pending values are forced before printing"),
        }
        Ok(())
    }

    fn symbol(&mut self, e: Expr, id: SymbolId) -> Result<(), Error> {
        let def = self.ctx.symbol_definition(id)?;
        if def.fresh.is_some() {
            return self.exact_data(e);
        }
        if name::bare_symbol(self.ctx, def.name, def.decorations) {
            self.out.push_str(def.name);
            return Ok(());
        }
        let function = name::function_domain(self.ctx, def.domain)?;
        self.out.push_str(if function.is_some() {
            "Function("
        } else {
            "Symbol("
        });
        name::write_string(def.name, self.out);
        if !def.decorations.is_empty() {
            self.out.push_str(", decorations=");
            name::write_decorations(def.decorations, self.out);
        }
        if let Some((codomain, arity)) = function {
            self.out.push_str(", codomain=");
            self.expression(codomain, level::OR)?;
            if let Some(arity) = arity {
                self.out.push_str(", arity=");
                self.expression(arity, level::OR)?;
            }
        } else if let Some(domain) = def.domain {
            self.out.push_str(", domain=");
            self.expression(domain, level::OR)?;
        }
        self.out.push(')');
        Ok(())
    }

    fn operator_formula(&mut self, label: Option<&str>, formula: Expr) -> Result<(), Error> {
        let NodeView::Lambda { body, .. } = self.ctx.view(formula)? else {
            unreachable!()
        };
        self.out.push_str("Operator.from_formula(");
        if let Some(label) = label {
            name::write_string(label, self.out);
            self.out.push_str(", ");
        }
        let parameter = operator_parameter(self.ctx, body)?;
        self.out.push_str("lambda ");
        self.out.push_str(&parameter);
        self.out.push_str(": ");
        let previous = self.operator_parameter.replace(parameter);
        self.expression(body, level::OR)?;
        self.operator_parameter = previous;
        self.out.push(')');
        Ok(())
    }

    #[cold]
    fn numeric(&mut self, value: Number) -> Result<(), Error> {
        let (option, precision) = match value {
            Number::Float(numerator, denominator, bits) => {
                // Python limits decimal integer literals (4300 digits by
                // default). Use exact Verin math text for large components.
                if numerator.bit_length().max(denominator.bit_length()) > 2000 {
                    let mut math = String::from("Float(");
                    write_integer(&mut math, &numerator, false);
                    if denominator != Integer::ONE {
                        math.push('/');
                        write_integer(&mut math, &denominator, false);
                    }
                    math.push_str(", bits=");
                    crate::numbers::write_unsigned(&mut math, bits);
                    math.push(')');
                    self.out.push_str("Expression.parse(");
                    name::write_string(&math, self.out);
                    self.out.push(')');
                    return Ok(());
                }
                self.out.push_str("Float(");
                if denominator == Integer::ONE {
                    write_integer(self.out, &numerator, false);
                } else {
                    self.out.push_str("Rational(");
                    write_integer(self.out, &numerator, false);
                    self.out.push_str(", ");
                    write_integer(self.out, &denominator, false);
                    self.out.push(')');
                }
                self.out.push_str(", ");
                ("bits", bits)
            }
            Number::Approximation(source, option, amount) => {
                self.receiver(source)?;
                self.out.push_str(".numeric(");
                (option, amount)
            }
        };
        self.out.push_str(option);
        self.out.push('=');
        crate::numbers::write_unsigned(self.out, precision);
        self.out.push(')');
        Ok(())
    }

    /// Only use math text for an inert value if its names have unambiguous
    /// spellings. Otherwise keep the exact value (including decorators and
    /// declarations) in the same data-only format used for expression pickle.
    fn inert(&mut self, e: Expr) -> Result<(), Error> {
        let mut seen = verin_kernel::IdSet::default();
        let mut pending = vec![e];
        while let Some(part) = pending.pop() {
            let part = self.ctx.force(part)?;
            if !seen.insert(part) {
                continue;
            }
            self.ctx.check()?;
            match self.ctx.view(part)? {
                NodeView::Symbol(id) => {
                    let definition = self.ctx.symbol_definition(id)?;
                    if definition.fresh.is_some()
                        || (!name::bare_symbol(self.ctx, definition.name, definition.decorations)
                            || matches!(definition.name, "I" | "E" | "pi" | "oo"))
                    {
                        return self.exact_data(e);
                    }
                }
                NodeView::Call { arguments, .. } => pending.extend_from_slice(arguments),
                NodeView::Apply { head, arguments } => {
                    pending.push(head);
                    pending.extend_from_slice(arguments);
                }
                NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                    pending.push(body)
                }
                NodeView::Guarded { value, conditions } => {
                    pending.push(value);
                    pending.extend_from_slice(conditions);
                }
                _ => {}
            }
        }
        let mut text = String::new();
        crate::one_line::write_with_scope(self.ctx, e, &mut text, &self.scope, &[], true)?;
        self.out.push_str("Expression.parse(");
        name::write_string(&text, self.out);
        self.out.push(')');
        Ok(())
    }

    fn exact_data(&mut self, e: Expr) -> Result<(), Error> {
        use std::fmt::Write as _;
        let data = verin_storage::encode_expression(self.ctx, e)?;
        self.out.push_str("__import__('verin._verin', fromlist=['_unpickle_expression'])._unpickle_expression(bytes.fromhex('");
        for (index, byte) in data.into_iter().enumerate() {
            if index.is_multiple_of(4096) {
                self.ctx.check()?;
            }
            write!(self.out, "{byte:02x}").unwrap();
        }
        self.out.push_str("'))");
        Ok(())
    }

    fn call(&mut self, e: Expr, function: FunctionId, arguments: &'w [Expr]) -> Result<(), Error> {
        if self.ctx.registry().function("solution") == Some(function) {
            return self.exact_data(e);
        }
        if verin_rewriting::binder::names(self.ctx, e)?.is_some()
            || matches!(
                self.ctx
                    .registry()
                    .function_descriptor(function)
                    .map(|f| f.name.as_str()),
                Some("root" | "root_sum" | "RootSum" | "integral")
            )
            || verin_incomplete::view(self.ctx, e, function, arguments)?.is_some()
        {
            self.inert(e)?;
            return Ok(());
        }
        if let [value, index] = arguments
            && self
                .ctx
                .registry()
                .function_descriptor(function)
                .is_some_and(|d| d.name == "vector_component" && d.decorations.is_empty())
        {
            self.receiver(*value)?;
            self.out.push('[');
            self.expression(*index, level::SUM)?;
            self.out.push(']');
            return Ok(());
        }
        if crate::rings::write(self.ctx, self, function, arguments, true)? {
            return Ok(());
        }
        if self.units
            && let Some(units::Display { value, scale, .. }) = units::display(self.ctx, e)?
        {
            self.receiver(value)?;
            self.out.push_str(".convert_units(");
            self.expression(scale, level::SUM)?;
            self.out.push(')');
            return Ok(());
        }
        if self.units
            && let Some((value, kind)) = units::kind(self.ctx, e)?
        {
            self.receiver(value)?;
            self.out.push_str(".as_kind(units.");
            self.out.push_str(&kind);
            self.out.push(')');
            return Ok(());
        }
        match (classify(function), arguments) {
            (Operator::Add, _) => self.sum(arguments),
            (Operator::Multiply, _) => self.product(arguments, false),
            (Operator::Power, [base, exponent]) => {
                let (_, view) = resolve(self.ctx, e, false)?;
                if is_reciprocal(self.ctx, &view, false)? {
                    self.product(std::slice::from_ref(&e), false)
                } else {
                    self.power(*base, *exponent, false)
                }
            }
            (Operator::Relation(relation), [left, right]) => {
                self.receiver(*left)?;
                self.out.push_str(match relation {
                    Relation::Equal => ".equal_to(",
                    Relation::NotEqual => ".not_equal_to(",
                    Relation::Less => ".less_than(",
                    Relation::LessOrEqual => ".less_than_or_equal_to(",
                    Relation::Greater => ".greater_than(",
                    Relation::GreaterOrEqual => ".greater_than_or_equal_to(",
                    Relation::Element => ".element_of(",
                });
                self.expression(*right, level::OR)?;
                self.out.push(')');
                Ok(())
            }
            (Operator::And, [_, _, ..]) => self.joined(arguments, " & ", level::SUM),
            (Operator::Or, [_, _, ..]) => self.joined(arguments, " | ", level::AND),
            (Operator::Not, [operand]) => {
                self.out.push('~');
                self.expression(*operand, level::UNARY)
            }
            (Operator::Implies, [left, right]) => {
                self.receiver(*left)?;
                self.out.push_str(".implies(");
                self.expression(*right, level::OR)?;
                self.out.push(')');
                Ok(())
            }
            (Operator::True, []) => {
                self.out.push_str("Condition.true");
                Ok(())
            }
            (Operator::False, []) => {
                self.out.push_str("Condition.false");
                Ok(())
            }
            (Operator::Tuple, _) => {
                self.out.push_str("Tuple");
                self.arguments(arguments)
            }
            (Operator::Other, [operand]) if let Some(method) = method_name(self.ctx, function)? => {
                self.receiver(*operand)?;
                self.out.push('.');
                self.out.push_str(method);
                self.out.push_str("()");
                Ok(())
            }
            (Operator::Hold, _) => {
                self.out.push_str("hold");
                self.arguments(arguments)
            }
            _ if self.units
                && units::may_have_units(self.ctx, e)?
                && let Some(name) = units::unit_name(self.ctx, e)? =>
            {
                self.out.push_str(if name.contains('.') {
                    "units."
                } else {
                    "units.si."
                });
                self.out.push_str(&name);
                Ok(())
            }
            _ => {
                if function == BuiltinFunction::Piecewise.id() {
                    return self.piecewise(arguments);
                }
                let descriptor = name::descriptor(self.ctx, function)?;
                if let [x, y] = arguments
                    && descriptor.name == "arctan_xy"
                    && descriptor.decorations.is_empty()
                {
                    self.out.push_str("arctan(x=");
                    self.expression(*x, level::OR)?;
                    self.out.push_str(", y=");
                    self.expression(*y, level::OR)?;
                    self.out.push(')');
                    return Ok(());
                }
                if descriptor.decorations.is_empty() && self.special(&descriptor.name, arguments)? {
                    return Ok(());
                }
                if let [operands @ .., m] = arguments
                    && descriptor.decorations.is_empty()
                    && matches!(
                        descriptor.name.as_str(),
                        "elliptic_integral_first_kind"
                            | "elliptic_integral_second_kind"
                            | "elliptic_integral_third_kind"
                    )
                {
                    self.out.push_str("special.");
                    self.out.push_str(&descriptor.name);
                    self.out.push('(');
                    let (amplitude, characteristic) =
                        if descriptor.name == "elliptic_integral_third_kind" {
                            let [amplitude @ .., n] = operands else {
                                unreachable!("third-kind integral takes a characteristic")
                            };
                            (amplitude, Some(n))
                        } else {
                            (operands, None)
                        };
                    if let [phi] = amplitude {
                        self.expression(*phi, level::OR)?;
                        self.out.push_str(", ");
                    }
                    if let Some(n) = characteristic {
                        self.out.push_str("characteristic=");
                        self.expression(*n, level::OR)?;
                        self.out.push_str(", ");
                    }
                    self.out.push_str("parameter=");
                    self.expression(*m, level::OR)?;
                    self.out.push(')');
                    return Ok(());
                }
                if descriptor.name == "ImageSet"
                    && descriptor.decorations.is_empty()
                    && let [element, parameters @ ..] = arguments
                {
                    return self.image_set(*element, parameters);
                }
                if let Some(value) = numeric_value::read(self.ctx, &descriptor.name, arguments)? {
                    return self.numeric(value);
                }
                if descriptor.name == "ComplexInterval"
                    && let [real, imaginary] = arguments
                {
                    self.out.push_str("ComplexInterval(real=");
                    self.expression(*real, level::OR)?;
                    self.out.push_str(", imaginary=");
                    self.expression(*imaginary, level::OR)?;
                    self.out.push(')');
                    return Ok(());
                }
                if descriptor.name == "rule"
                    && let [lambda] = arguments
                    && let NodeView::Lambda { body, .. } = self.ctx.view(*lambda)?
                    && let (body, guards) = match self.ctx.view(body)? {
                        NodeView::Guarded { value, conditions } => (value, conditions),
                        _ => (body, &[][..]),
                    }
                    && let NodeView::Call {
                        function: head,
                        arguments: [pattern, becomes, condition],
                    } = self.ctx.view(body)?
                    && head == BuiltinFunction::Tuple.id()
                {
                    let becomes = self.ctx.guarded(*becomes, guards)?;
                    return self.rule(*pattern, becomes, *condition);
                }
                if descriptor.name == "sequence_pattern_variable"
                    && let Some((name, minimum)) = verin_rewriting::sequence_spelling(self.ctx, e)
                {
                    self.out.push_str("SequencePatternVariable(");
                    name::write_string(&name, self.out);
                    if minimum == 1 {
                        self.out.push_str(", minimum=1");
                    }
                    self.out.push(')');
                    return Ok(());
                }
                if descriptor.name == "function_table_lookup"
                    && let Some(table) = verin_rewriting::table_parts(self.ctx, e)?
                {
                    return self.table(table);
                }
                if descriptor.name == "pattern_variable"
                    && let [name, domain, matches, default] = arguments
                    && let NodeView::Slot(slot) = self.ctx.view(*name)?
                {
                    self.out.push_str("pattern_variables(\"a");
                    write_unsigned(self.out, u64::from(slot));
                    self.out.push('"');
                    for (option, part) in [
                        ("domain", domain),
                        ("matches", matches),
                        ("default", default),
                    ] {
                        if !matches!(self.ctx.view(*part)?, NodeView::Call { function, arguments: [] } if function == BuiltinFunction::Tuple.id())
                        {
                            self.out.push_str(", ");
                            self.out.push_str(option);
                            self.out.push('=');
                            if option == "matches"
                                && let NodeView::Function(function) = self.ctx.view(*part)?
                                && Some(function) == self.ctx.registry().function("matrix")
                            {
                                self.out.push_str("Matrix");
                            } else {
                                self.expression(*part, level::OR)?;
                            }
                        }
                    }
                    self.out.push_str(")[0]");
                    return Ok(());
                }
                if matches!(
                    descriptor.name.as_str(),
                    "root"
                        | "root_sum"
                        | "RootSum"
                        | "no_limit"
                        | "time_limit"
                        | "memory_limit"
                        | "uncomputed"
                ) {
                    // These inert heads have no corresponding Python callable.
                    self.inert(e)?;
                    return Ok(());
                }
                name::write_function(self.ctx, function, self.out)?;
                let nullary = descriptor.arity == Some(0);
                if !(nullary && arguments.is_empty()) {
                    self.arguments(arguments)?;
                }
                Ok(())
            }
        }
    }

    #[cold]
    fn table(&mut self, table: verin_rewriting::TableParts<'w>) -> Result<(), Error> {
        self.out.push_str("Function.from_table({");
        for (index, &[key, value]) in table.rows.iter().enumerate() {
            if index != 0 {
                self.out.push_str(", ");
            }
            let NodeView::Call { arguments, .. } = self.ctx.view(key)? else {
                unreachable!("table keys are tuples");
            };
            self.out.push('(');
            self.joined(arguments, ", ", level::OR)?;
            if arguments.len() == 1 {
                self.out.push(',');
            }
            self.out.push_str("): ");
            self.expression(value, level::OR)?;
        }
        self.out.push_str("})");
        if let Some(arguments) = table.arguments {
            self.out.push('(');
            self.joined(arguments, ", ", level::OR)?;
            self.out.push(')');
        }
        Ok(())
    }

    fn rule(&mut self, pattern: Expr, becomes: Expr, condition: Expr) -> Result<(), Error> {
        self.out.push_str("Rule(");
        self.expression(pattern, level::OR)?;
        self.out.push_str(", becomes=");
        self.expression(becomes, level::OR)?;
        if !matches!(self.ctx.view(condition)?, NodeView::Call { function, arguments: [] } if function == BuiltinFunction::True.id())
        {
            self.out.push_str(", where=");
            self.expression(condition, level::OR)?;
        }
        self.out.push(')');
        Ok(())
    }

    /// `Piecewise((1, x.not_equal_to(0)), otherwise=0)`.
    #[cold]
    #[inline(never)]
    fn piecewise(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        self.out.push_str("Piecewise(");
        for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
            if index > 0 {
                self.out.push_str(", ");
            }
            if crate::piecewise::is_otherwise(self.ctx, pair[1])? {
                self.out.push_str("otherwise=");
                self.expression(pair[0], level::OR)?;
            } else {
                self.arguments(pair)?;
            }
        }
        self.out.push(')');
        Ok(())
    }

    fn image_set(&mut self, element: Expr, parameters: &[Expr]) -> Result<(), Error> {
        self.out.push_str("ImageSet(");
        if let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(element)?
            && function == BuiltinFunction::Tuple.id()
        {
            self.out.push('(');
            self.joined(arguments, ", ", level::OR)?;
            if arguments.len() == 1 {
                self.out.push(',');
            }
            self.out.push(')');
        } else {
            self.expression(element, level::OR)?;
        }
        let (parameters, condition) = match parameters.split_last() {
            Some((&last, rest)) if !matches!(self.ctx.view(last)?, NodeView::Symbol(_)) => {
                (rest, Some(last))
            }
            _ => (parameters, None),
        };
        for &parameter in parameters {
            self.out.push_str(", ");
            self.expression(parameter, level::OR)?;
        }
        if let Some(condition) = condition {
            self.out.push_str(", where=");
            self.expression(condition, level::OR)?;
        }
        self.out.push(')');
        Ok(())
    }

    fn arguments(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        self.out.push('(');
        self.joined(arguments, ", ", level::OR)?;
        self.out.push(')');
        Ok(())
    }

    fn joined(&mut self, items: &[Expr], separator: &str, required: u8) -> Result<(), Error> {
        for (index, &item) in items.iter().enumerate() {
            if index > 0 {
                self.out.push_str(separator);
            }
            self.expression(item, required)?;
        }
        Ok(())
    }

    fn sum(&mut self, terms: &[Expr]) -> Result<(), Error> {
        let range = order_terms(self.ctx, terms, false, &mut self.scratch)?;
        for index in range.clone() {
            let term = self.scratch.terms[index].1;
            if index == range.start {
                self.expression(term, level::PRODUCT)?;
            } else if is_negative_term(self.ctx, term, false)? {
                self.out.push_str(" - ");
                let (_, view) = resolve(self.ctx, term, false)?;
                match view {
                    NodeView::Integer(value) => self.integer(value, true),
                    NodeView::Rational(value) => {
                        self.out.push_str("Rational(");
                        write_literal(self.out, value.numerator(), true);
                        self.out.push_str(", ");
                        write_literal(self.out, value.denominator(), false);
                        self.out.push(')');
                    }
                    NodeView::Call { arguments: [], .. } => self.out.push_str("infinity"),
                    NodeView::Call { arguments, .. } => self.product(arguments, true)?,
                    _ => unreachable!("only numbers, products, and -∞ are negative terms"),
                }
            } else {
                self.out.push_str(" + ");
                self.expression(term, level::PRODUCT)?;
            }
        }
        self.scratch.terms.truncate(range.start);
        Ok(())
    }

    fn product(&mut self, factors: &[Expr], absolute: bool) -> Result<(), Error> {
        let product = split_product(self.ctx, factors, false, &mut self.scratch)?;
        if product.negative && !absolute {
            self.out.push('-');
        }
        if product.numerator_count() == 0 {
            self.integer(&Integer::ONE, false);
        }
        let mut first = true;
        if let Some(coefficient) = product.numerator_coefficient {
            self.integer(coefficient, true);
            first = false;
        }
        for index in product.numerator.clone() {
            if !first {
                self.out.push('*');
            }
            first = false;
            let factor = self.scratch.factors[index];
            self.expression(factor, level::UNARY)?;
        }
        if product.has_denominator() {
            self.out.push('/');
            let grouped = product.denominator_count() > 1;
            if grouped {
                self.out.push('(');
            }
            let mut first = true;
            if let Some(coefficient) = product.denominator_coefficient {
                write_literal(self.out, coefficient, true);
                first = false;
            }
            for index in product.denominator.clone() {
                if !first {
                    self.out.push('*');
                }
                first = false;
                let factor = self.scratch.factors[index];
                self.reciprocal(factor)?;
            }
            if grouped {
                self.out.push(')');
            }
        }
        self.scratch.factors.truncate(product.numerator.start);
        Ok(())
    }

    fn reciprocal(&mut self, factor: Expr) -> Result<(), Error> {
        let (_, view) = resolve(self.ctx, factor, false)?;
        let NodeView::Call {
            arguments: [base, exponent],
            ..
        } = view
        else {
            unreachable!("reciprocal factors are powers")
        };
        let (_, exponent_view) = resolve(self.ctx, *exponent, false)?;
        if matches!(exponent_view, NodeView::Integer(n) if small(n) == Some(-1)) {
            return self.expression(*base, level::UNARY);
        }
        self.power(*base, *exponent, true)
    }

    /// `x**2`, `x**Rational(1, 2)`, `x**(y + 1)`; `negated` writes the
    /// exponent's magnitude.
    fn power(&mut self, base: Expr, exponent: Expr, negated: bool) -> Result<(), Error> {
        let (exponent, view) = resolve(self.ctx, exponent, false)?;
        // A power of integers stays a power only when it is too large to
        // write out. Python must not compute it with its own ints.
        if matches!(view, NodeView::Integer(_)) && self.is_numeric(base)? {
            self.wrap_integer = true;
        }
        self.expression(base, level::PRIMARY)?;
        self.out.push_str("**");
        match view {
            NodeView::Integer(value) if negated => write_literal(self.out, value, true),
            NodeView::Rational(value) if negated => {
                self.out.push_str("Rational(");
                write_literal(self.out, value.numerator(), true);
                self.out.push_str(", ");
                write_literal(self.out, value.denominator(), false);
                self.out.push(')');
            }
            _ => self.expression(exponent, level::PRIMARY)?,
        }
        Ok(())
    }
}

impl crate::rings::Operands for Printer<'_, '_> {
    fn text(&mut self) -> &mut String {
        self.out
    }

    fn operand(&mut self, e: Expr, place: Place) -> Result<(), Error> {
        let required = match place {
            Place::Item => level::OR,
            Place::LeftTerm => level::SUM,
            Place::RightTerm | Place::LeftFactor => level::PRODUCT,
            Place::RightFactor | Place::Exponent => level::UNARY,
            Place::Base => level::PRIMARY,
        };
        let outer = std::mem::replace(&mut self.units, units::anywhere(self.ctx, e)?);
        self.wrap_integer = self.is_numeric(e)?;
        let printed = self.expression(e, required);
        self.units = outer;
        printed
    }
}

/// The complex-component functions other than `abs` (which Python's
/// built-in `abs` reaches) print as the Python methods that build them:
/// `z.conjugate()`, `z.real_part()`.
fn method_name(ctx: &Ctx<'_>, function: FunctionId) -> Result<Option<&'static str>, Error> {
    let descriptor = name::descriptor(ctx, function)?;
    if !descriptor.decorations.is_empty() {
        return Ok(None);
    }
    Ok(
        ["conjugate", "real_part", "imaginary_part", "sign", "phase"]
            .into_iter()
            .find(|method| *method == descriptor.name.as_str()),
    )
}
