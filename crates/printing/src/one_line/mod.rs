//! The one-line Unicode form: `x² + π·√2 + 1/2`, `1  (x ≠ 0)`.

pub(crate) mod name;
pub(crate) mod series;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView};

use crate::derivatives;
use crate::names::{subscript_digit, superscript_digit};
use crate::numbers::{small, write_fraction, write_integer, write_unsigned, write_unsigned_mapped};
use crate::numeric_value::{self, Number};
use crate::operators::{Operator, Relation, classify, level};
use crate::rings::Place;
use crate::structure::{
    Scratch, is_negative_term, is_reciprocal, negative_view, number_sign, order_terms, resolve,
    sort_key_from_view, split_product,
};
use crate::units;

pub(crate) fn write(ctx: &Ctx<'_>, e: Expr, out: &mut String) -> Result<(), Error> {
    write_with_scope(ctx, e, out, &crate::bound::Scope::new(e), &[], false)
}

pub(crate) fn write_with_scope<'w>(
    ctx: &Ctx<'w>,
    e: Expr,
    out: &mut String,
    scope: &crate::bound::Scope<'w>,
    slots: &[String],
    reconstruct: bool,
) -> Result<(), Error> {
    Printer {
        ctx,
        out,
        scope,
        scratch: Scratch::default(),
        slots: slots.to_vec(),
        units: units::anywhere(ctx, e)?,
        in_units: false,
        series_head: None,
        reconstruct,
    }
    .expression(e, level::GUARD)
}

struct Printer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    out: &'c mut String,
    scratch: Scratch,
    slots: Vec<String>,
    scope: &'c crate::bound::Scope<'w>,
    /// Whether the printed expression holds units at all.
    units: bool,
    /// Inside `[...]`: unit atoms print as bare symbols.
    in_units: bool,
    /// The series head's identifier, looked up once per print.
    series_head: Option<Option<FunctionId>>,
    reconstruct: bool,
}

/// `√`, `∛`, `∜` for exponents 1/2, 1/3, 1/4.
fn root_sign(denominator: i64) -> Option<char> {
    match denominator {
        2 => Some('√'),
        3 => Some('∛'),
        4 => Some('∜'),
        _ => None,
    }
}

fn is_minus_one(ctx: &Ctx<'_>, e: Expr, transparent: bool) -> Result<bool, Error> {
    let (_, view) = resolve(ctx, e, transparent)?;
    Ok(matches!(view, NodeView::Integer(n) if small(n) == Some(-1)))
}

/// `(-1)^(1/2)`, printed `ⅈ` (the parser reads it as `I`).
pub(crate) fn is_imaginary_unit(ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<bool, Error> {
    imaginary_unit(ctx, arguments, true)
}

fn imaginary_unit(ctx: &Ctx<'_>, arguments: &[Expr], transparent: bool) -> Result<bool, Error> {
    let [base, exponent] = arguments else {
        return Ok(false);
    };
    let (_, exponent) = resolve(ctx, *exponent, transparent)?;
    let half = matches!(exponent, NodeView::Rational(q)
        if small(q.numerator()) == Some(1) && small(q.denominator()) == Some(2));
    Ok(half && is_minus_one(ctx, *base, transparent)? && imaginary_unit_registered(ctx))
}

/// `ⅈ` reads back as `I` only where the area defining `I` is loaded.
fn imaginary_unit_registered(ctx: &Ctx<'_>) -> bool {
    ctx.registry().function("I").is_some()
}

impl<'w> Printer<'_, 'w> {
    /// Prints `e`, in parentheses if it binds more loosely than `required`.
    fn expression(&mut self, e: Expr, required: u8) -> Result<(), Error> {
        let (e, view) = resolve(self.ctx, e, !self.reconstruct)?;
        self.expression_from_view(e, view, required)
    }

    fn expression_from_view(
        &mut self,
        e: Expr,
        view: NodeView<'w>,
        required: u8,
    ) -> Result<(), Error> {
        self.scope.visit(self.ctx)?;
        if !self.reconstruct
            && matches!(view, NodeView::Call { .. })
            && let Some(number) = verin_rewriting::numeric_presentation::read(self.ctx, e)?
            && let Some(text) = number.text
        {
            if required > level::PRODUCT && text.starts_with('-') {
                self.out.push('(');
                self.out.push_str(&text);
                self.out.push(')');
            } else {
                self.out.push_str(&text);
            }
            return Ok(());
        }
        if required > level::GUARD && self.level(&view)? < required {
            self.out.push('(');
            self.node(e, view)?;
            self.out.push(')');
            Ok(())
        } else {
            self.node(e, view)
        }
    }

    fn level(&self, view: &NodeView<'w>) -> Result<u8, Error> {
        Ok(match view {
            NodeView::Integer(_) | NodeView::Rational(_) => match number_sign(view) {
                Some(false) if matches!(view, NodeView::Integer(_)) => level::ATOM,
                _ => level::PRODUCT,
            },
            NodeView::Guarded { .. } => level::GUARD,
            NodeView::Call { function, .. }
                if *function == BuiltinFunction::NegativeInfinity.id() =>
            {
                level::PRODUCT
            }
            NodeView::Call {
                function,
                arguments,
            } => match classify(*function) {
                Operator::Add => level::SUM,
                Operator::Multiply => level::PRODUCT,
                Operator::Power if is_reciprocal(self.ctx, view, !self.reconstruct)? => {
                    level::PRODUCT
                }
                Operator::Power if imaginary_unit(self.ctx, arguments, !self.reconstruct)? => {
                    level::ATOM
                }
                Operator::Power => level::POWER,
                Operator::Relation(_) => level::RELATION,
                Operator::And | Operator::Or if arguments.len() < 2 => level::ATOM,
                Operator::And => level::AND,
                Operator::Or => level::OR,
                Operator::Not => level::NOT,
                Operator::Implies => level::IMPLIES,
                _ => level::ATOM,
            },
            _ => level::ATOM,
        })
    }

    fn node(&mut self, e: Expr, view: NodeView<'w>) -> Result<(), Error> {
        match view {
            NodeView::Integer(value) => write_integer(self.out, value, false),
            NodeView::Rational(value) => write_fraction(self.out, value, false),
            NodeView::Symbol(id) => name::write_symbol(self.ctx, id, self.scope, self.out)?,
            NodeView::Function(id) => name::write_function(self.ctx, id, self.out)?,
            NodeView::Slot(index) => {
                if (index as usize) < self.slots.len() {
                    self.out
                        .push_str(&self.slots[self.slots.len() - 1 - index as usize]);
                } else {
                    self.out.push('#');
                    write_unsigned(self.out, u64::from(index) + 1 - self.slots.len() as u64);
                }
            }
            NodeView::Lambda { arity, body } => {
                let names = self.scope.fresh(self.ctx, arity, &self.slots)?;
                self.out.push('(');
                if arity != 1 {
                    self.out.push('(');
                }
                self.out.push_str(&names.join(", "));
                if arity != 1 {
                    self.out.push(')');
                }
                self.out.push_str(" ↦ ");
                let depth = self.slots.len();
                self.slots.extend(names.into_iter().rev());
                self.expression(body, level::IMPLIES)?;
                self.slots.truncate(depth);
                self.out.push(')');
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments)?,
            NodeView::Apply { head, arguments } => {
                self.head(head, arguments.len())?;
                self.arguments(arguments)?;
            }
            NodeView::Guarded { value, conditions } => {
                self.expression(value, level::IMPLIES)?;
                self.out.push_str("  (");
                self.list(conditions)?;
                self.out.push(')');
            }
            // `resolve` forces pending values.
            NodeView::Operator {
                name: Some(name), ..
            } => self.out.push_str(name),
            NodeView::Operator {
                name: None,
                formula,
            } => {
                self.out.push_str("Operator(");
                self.expression(formula, level::IMPLIES)?;
                self.out.push(')');
            }
            NodeView::Pending(_) => unreachable!("pending values are forced before printing"),
        }
        Ok(())
    }

    /// An applied head: `f′` or `∂₁f` for derivatives of a function.
    fn head(&mut self, head: Expr, arguments: usize) -> Result<(), Error> {
        let Some(partials) = derivatives::partials(self.ctx, head)? else {
            return self.expression(head, level::ATOM);
        };
        if let Some(count) = partials.primes(arguments) {
            self.expression(partials.base, level::ATOM)?;
            derivatives::write_primes(count, self.out);
            return Ok(());
        }
        for &position in &partials.positions {
            self.out.push('∂');
            write_unsigned_mapped(self.out, position, subscript_digit);
        }
        self.expression(partials.base, level::ATOM)
    }

    #[cold]
    fn numeric(&mut self, value: Number) -> Result<(), Error> {
        let (option, precision) = match value {
            Number::Float(numerator, denominator, bits) => {
                self.out.push_str("Float(");
                write_integer(self.out, &numerator, false);
                if denominator != Integer::ONE {
                    self.out.push('/');
                    write_integer(self.out, &denominator, false);
                }
                ("bits", bits)
            }
            Number::Approximation(source, option, amount) => {
                self.out.push_str("numeric(");
                self.expression(source, level::GUARD)?;
                (option, amount)
            }
        };
        self.out.push_str(", ");
        self.out.push_str(option);
        self.out.push('=');
        crate::numbers::write_unsigned(self.out, precision);
        self.out.push(')');
        Ok(())
    }

    fn call(&mut self, e: Expr, function: FunctionId, arguments: &'w [Expr]) -> Result<(), Error> {
        // Plain arithmetic cannot be a diagnostic or a named binder. Do
        // not probe those presentation hooks on every term of a polynomial.
        if !self.units {
            match function {
                f if f == BuiltinFunction::Add.id() => return self.sum(arguments),
                f if f == BuiltinFunction::Multiply.id() => return self.product(arguments, false),
                f if f == BuiltinFunction::Power.id() => {
                    if let [base, exponent] = arguments {
                        return self.power_call(e, *base, *exponent);
                    }
                }
                _ => {}
            }
        }
        if let Some(invocation) = verin_incomplete::view(self.ctx, e, function, arguments)? {
            use crate::code::name::write_string;
            self.out.push_str("incomplete(");
            write_string(invocation.reason.label(), self.out);
            self.out.push_str(", ");
            self.out.push_str(invocation.display_name());
            self.out.push('(');
            for (position, index) in invocation
                .display_inputs(self.ctx, self.reconstruct)?
                .into_iter()
                .enumerate()
            {
                if position != 0 {
                    self.out.push_str(", ");
                }
                if let Some(text) = invocation.input_text(self.ctx, index)? {
                    write_string(&text, self.out);
                } else {
                    self.expression(invocation.inputs[index], level::GUARD)?;
                }
            }
            self.out.push_str("))");
            return Ok(());
        }
        if let Some(text) = verin_incomplete::read_text(self.ctx, e)? {
            crate::code::name::write_string(&text, self.out);
            return Ok(());
        }
        match crate::bound::view(self.ctx, e)? {
            Some(crate::bound::View::Fold {
                head,
                body,
                indices,
                over,
            }) => {
                self.out.push_str(head);
                return self.arguments(&[body, indices, over]);
            }
            Some(crate::bound::View::Outcome { problem, evidence }) => {
                let mut parts = vec![problem];
                parts.extend_from_slice(evidence);
                self.out.push_str("no_limit");
                return self.arguments(&parts);
            }
            None => {}
        }
        if self.units
            && let Some(units::Display {
                coefficient, scale, ..
            }) = units::display(self.ctx, e)?
        {
            if let Some(decimal) = units::decimal(self.ctx, coefficient)? {
                self.out.push_str(&decimal);
            } else {
                self.expression(coefficient, level::PRODUCT)?;
            }
            self.out.push(' ');
            self.out
                .push_str(units::temperature_symbol(self.ctx, scale)?);
            return Ok(());
        }
        if self.units
            && let Some((value, _)) = units::kind(self.ctx, e)?
        {
            return self.expression(value, level::PRODUCT);
        }
        match (classify(function), arguments) {
            (Operator::Add, _) => self.sum(arguments),
            (Operator::Multiply, _) if self.units && units::may_have_units(self.ctx, e)? => {
                self.unit_product(arguments, false)
            }
            (Operator::Multiply, _) => self.product(arguments, false),
            (Operator::Power, _)
                if self.units && !self.in_units && units::is_unit_factor(self.ctx, e)? =>
            {
                self.bracketed(&[e])
            }
            (Operator::Power, [base, exponent]) => self.power_call(e, *base, *exponent),
            (Operator::Relation(relation), [left, right]) => {
                self.expression(*left, level::SUM)?;
                self.out.push_str(match relation {
                    Relation::Equal => " = ",
                    Relation::NotEqual => " ≠ ",
                    Relation::Less => " < ",
                    Relation::LessOrEqual => " ≤ ",
                    Relation::Greater => " > ",
                    Relation::GreaterOrEqual => " ≥ ",
                    Relation::Element => " ∈ ",
                });
                self.expression(*right, level::SUM)
            }
            (Operator::And, [_, _, ..]) => self.joined(arguments, " ∧ ", level::NOT),
            (Operator::Or, [_, _, ..]) => self.joined(arguments, " ∨ ", level::AND),
            (Operator::Not, [operand]) => {
                self.out.push('¬');
                // Parenthesized unless atomic: `¬(x = 1)`, never `¬x = 1`.
                self.expression(*operand, level::ATOM)
            }
            (Operator::Implies, [left, right]) => {
                self.expression(*left, level::OR)?;
                self.out.push_str(" ⇒ ");
                self.expression(*right, level::IMPLIES)
            }
            (Operator::Tuple, _) => {
                self.out.push('(');
                self.list(arguments)?;
                if arguments.len() == 1 {
                    self.out.push(',');
                }
                self.out.push(')');
                Ok(())
            }
            (Operator::Other, [operand]) if function == BuiltinFunction::Magnitude.id() => {
                self.magnitude(*operand)
            }
            _ => {
                if function == BuiltinFunction::Piecewise.id() {
                    return self.piecewise(arguments);
                }
                if self.units
                    && units::may_have_units(self.ctx, e)?
                    && let Some(unit) = units::unit_name(self.ctx, e)?
                {
                    return self.unit(&unit);
                }
                // The series head has at least six arguments: other calls
                // never pay for the lookup.
                if arguments.len() >= 6
                    && *self
                        .series_head
                        .get_or_insert_with(|| series::head(self.ctx))
                        == Some(function)
                    && let Some(parts) = series::parts(self.ctx, arguments)?
                {
                    return self.series(parts);
                }
                if crate::rings::write(self.ctx, self, function, arguments, false)? {
                    return Ok(());
                }
                let descriptor = self.ctx.registry().function_descriptor(function);
                if let [value, index] = arguments
                    && descriptor
                        .is_some_and(|d| d.name == "vector_component" && d.decorations.is_empty())
                {
                    self.expression(*value, level::ATOM)?;
                    self.out.push('[');
                    self.expression(*index, level::SUM)?;
                    self.out.push(']');
                    return Ok(());
                }

                if let [x, y] = arguments
                    && descriptor.is_some_and(|d| d.name == "arctan_xy" && d.decorations.is_empty())
                {
                    self.out.push_str("arctan(x=");
                    let start = self.out.len();
                    self.expression(*x, level::OR)?;
                    let end = self.out.len();
                    self.out.push_str(", y=");
                    if x == y {
                        self.out.extend_from_within(start..end);
                    } else {
                        self.expression(*y, level::OR)?;
                    }
                    self.out.push(')');
                    return Ok(());
                }
                if let [operands @ .., m] = arguments
                    && let Some(d) = descriptor
                    && d.decorations.is_empty()
                    && matches!(
                        d.name.as_str(),
                        "elliptic_integral_first_kind"
                            | "elliptic_integral_second_kind"
                            | "elliptic_integral_third_kind"
                    )
                {
                    self.out.push_str(&d.name);
                    self.out.push('(');
                    let (amplitude, characteristic) = if d.name == "elliptic_integral_third_kind" {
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
                if let [element, parameters @ .., condition] = arguments
                    && !parameters.is_empty()
                    && descriptor.is_some_and(|d| d.name == "ImageSet" && d.decorations.is_empty())
                    && !matches!(self.ctx.view(*condition)?, NodeView::Symbol(_))
                {
                    self.out.push_str("ImageSet(");
                    self.expression(*element, level::GUARD)?;
                    for &parameter in parameters {
                        self.out.push_str(", ");
                        self.expression(parameter, level::GUARD)?;
                    }
                    self.out.push_str(", where=");
                    self.expression(*condition, level::GUARD)?;
                    self.out.push(')');
                    return Ok(());
                }
                if let Some(descriptor) = descriptor
                    && let Some(value) = numeric_value::read(self.ctx, &descriptor.name, arguments)?
                {
                    return self.numeric(value);
                }
                name::write_function(self.ctx, function, self.out)?;
                let nullary = descriptor.is_some_and(|descriptor| descriptor.arity == Some(0));
                if !(nullary && arguments.is_empty()) {
                    self.call_arguments(arguments)?;
                }
                Ok(())
            }
        }
    }

    /// A function's arguments. When every argument is the same node
    /// (`f(e, e)`), its text is printed once and copied, so a DAG of such
    /// calls prints in time linear in its text.
    fn call_arguments(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        match arguments {
            [first, rest @ ..] if !rest.is_empty() && rest.iter().all(|e| e == first) => {
                self.repeated_arguments(*first, arguments.len())
            }
            _ => self.arguments(arguments),
        }
    }

    #[cold]
    #[inline(never)]
    fn repeated_arguments(&mut self, argument: Expr, count: usize) -> Result<(), Error> {
        const OPEN: &str = "(";
        const CLOSE: &str = ")";
        let start = self.out.len() + OPEN.len();
        self.arguments(std::slice::from_ref(&argument))?;
        let end = self.out.len() - CLOSE.len();
        self.out.truncate(end);
        for _ in 1..count {
            if end - start >= 4096 {
                self.ctx.check()?;
            } else {
                self.scope.visit(self.ctx)?;
            }
            self.out.push_str(", ");
            self.out.extend_from_within(start..end);
        }
        self.out.push_str(CLOSE);
        Ok(())
    }

    /// `|x|`. Out of line so `call`, which every node goes through, keeps
    /// its code as it was.
    #[inline(never)]
    fn magnitude(&mut self, operand: Expr) -> Result<(), Error> {
        self.out.push('|');
        self.expression(operand, level::SUM)?;
        self.out.push('|');
        Ok(())
    }

    /// `Piecewise((1, x ≠ 0), otherwise=0)`: each branch a pair, the
    /// otherwise branch (a final condition `true`) by keyword.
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
                self.expression(pair[0], level::IMPLIES)?;
            } else {
                self.arguments(pair)?;
            }
        }
        self.out.push(')');
        Ok(())
    }

    fn arguments(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        self.out.push('(');
        self.list(arguments)?;
        self.out.push(')');
        Ok(())
    }

    fn list(&mut self, items: &[Expr]) -> Result<(), Error> {
        self.joined(items, ", ", level::IMPLIES)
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
        if let [a, b] = terms {
            let transparent = !self.reconstruct;
            let (left, left_view) = resolve(self.ctx, *a, transparent)?;
            let left_key = sort_key_from_view(self.ctx, left_view, transparent)?;
            let (right, right_view) = resolve(self.ctx, *b, transparent)?;
            let (left, left_view, original, right, right_view) =
                if left_key <= sort_key_from_view(self.ctx, right_view, transparent)? {
                    (left, left_view, *b, right, right_view)
                } else {
                    (right, right_view, *a, left, left_view)
                };
            self.expression_from_view(left, left_view, level::PRODUCT)?;
            if negative_view(self.ctx, right_view, transparent)? {
                self.out.push_str(" - ");
                return self.absolute(original);
            }
            self.out.push_str(" + ");
            return self.expression_from_view(right, right_view, level::PRODUCT);
        }
        let range = order_terms(self.ctx, terms, !self.reconstruct, &mut self.scratch)?;
        for index in range.clone() {
            let term = self.scratch.terms[index].1;
            if index == range.start {
                self.expression(term, level::PRODUCT)?;
            } else {
                self.signed_term(term)?;
            }
        }
        self.scratch.terms.truncate(range.start);
        Ok(())
    }

    fn signed_term(&mut self, term: Expr) -> Result<(), Error> {
        if is_negative_term(self.ctx, term, !self.reconstruct)? {
            self.out.push_str(" - ");
            self.absolute(term)
        } else {
            self.out.push_str(" + ");
            self.expression(term, level::PRODUCT)
        }
    }

    /// A negative term without its sign.
    fn absolute(&mut self, term: Expr) -> Result<(), Error> {
        let (_, view) = resolve(self.ctx, term, !self.reconstruct)?;
        match view {
            NodeView::Integer(value) => write_integer(self.out, value, true),
            NodeView::Rational(value) => write_fraction(self.out, value, true),
            NodeView::Call { arguments, .. }
                if self.units && units::may_have_units(self.ctx, term)? =>
            {
                self.unit_product(arguments, true)?
            }
            NodeView::Call { arguments: [], .. } => self.out.push('∞'),
            NodeView::Call { arguments, .. } => self.product(arguments, true)?,
            _ => unreachable!("only numbers, products, and -∞ are negative terms"),
        }
        Ok(())
    }

    /// A unit atom: its symbol inside brackets, `[kg]` alone.
    #[inline(never)]
    fn unit(&mut self, name: &str) -> Result<(), Error> {
        if self.in_units {
            self.out.push_str(name);
        } else {
            self.out.push('[');
            self.out.push_str(name);
            self.out.push(']');
        }
        Ok(())
    }

    /// `3·x [kg·m/s²]`: the scalar part as a product, then the unit factors
    /// in brackets (the approved text syntax for units, so the one-line
    /// form parses back).
    #[inline(never)]
    fn unit_product(&mut self, factors: &[Expr], absolute: bool) -> Result<(), Error> {
        if self.in_units {
            return self.product(factors, absolute);
        }
        let Some(units::UnitSplit { scalars, units }) = units::split_units(self.ctx, factors)?
        else {
            return self.product(factors, absolute);
        };
        if scalars.is_empty() {
            return self.bracketed(&units);
        }
        self.product(&scalars, absolute)?;
        self.out.push(' ');
        self.bracketed(&units)
    }

    /// Unit factors in brackets: `[kg·m/s²]`, `[1/s]`.
    fn bracketed(&mut self, units: &[Expr]) -> Result<(), Error> {
        self.out.push('[');
        self.in_units = true;
        let printed = self.product(units, false);
        self.in_units = false;
        printed?;
        self.out.push(']');
        Ok(())
    }

    /// `-3·x/(2·y)`; the sign is left out when `absolute`.
    fn product(&mut self, factors: &[Expr], absolute: bool) -> Result<(), Error> {
        let product = split_product(self.ctx, factors, !self.reconstruct, &mut self.scratch)?;
        if product.negative && !absolute {
            self.out.push('-');
        }
        if product.numerator_count() == 0 {
            self.out.push('1');
        }
        let mut first = true;
        if let Some(coefficient) = product.numerator_coefficient {
            write_integer(self.out, coefficient, true);
            first = false;
        }
        for index in product.numerator.clone() {
            if !first {
                self.out.push('·');
            }
            first = false;
            let factor = self.scratch.factors[index];
            self.expression(factor, level::POWER)?;
        }
        if product.has_denominator() {
            self.out.push('/');
            let grouped = product.denominator_count() > 1;
            if grouped {
                self.out.push('(');
            }
            let mut first = true;
            if let Some(coefficient) = product.denominator_coefficient {
                write_integer(self.out, coefficient, true);
                first = false;
            }
            for index in product.denominator.clone() {
                if !first {
                    self.out.push('·');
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

    /// A power with a negative exponent, written with the exponent negated.
    fn reciprocal(&mut self, factor: Expr) -> Result<(), Error> {
        let (_, view) = resolve(self.ctx, factor, !self.reconstruct)?;
        let NodeView::Call {
            arguments: [base, exponent],
            ..
        } = view
        else {
            unreachable!("reciprocal factors are powers")
        };
        let (_, exponent_view) = resolve(self.ctx, *exponent, !self.reconstruct)?;
        if matches!(exponent_view, NodeView::Integer(n) if small(n) == Some(-1)) {
            return self.expression(*base, level::POWER);
        }
        self.power(*base, *exponent, true)
    }

    /// `x²`, `√x`, `x^(1/3)`, `x^y`; `negated` prints the exponent's magnitude.
    fn power_call(&mut self, e: Expr, base: Expr, exponent: Expr) -> Result<(), Error> {
        let (exponent, view) = resolve(self.ctx, exponent, !self.reconstruct)?;
        if number_sign(&view) == Some(true) {
            self.product(std::slice::from_ref(&e), false)
        } else {
            self.power_resolved(base, exponent, view, false)
        }
    }

    fn power(&mut self, base: Expr, exponent: Expr, negated: bool) -> Result<(), Error> {
        let (exponent, view) = resolve(self.ctx, exponent, !self.reconstruct)?;
        self.power_resolved(base, exponent, view, negated)
    }

    fn power_resolved(
        &mut self,
        base: Expr,
        exponent: Expr,
        view: NodeView<'w>,
        negated: bool,
    ) -> Result<(), Error> {
        match view {
            NodeView::Integer(value) => {
                self.expression(base, level::ATOM)?;
                match small(value) {
                    Some(n) if n >= 0 || negated => {
                        write_unsigned_mapped(self.out, n.unsigned_abs(), superscript_digit);
                    }
                    _ => {
                        self.out.push('^');
                        if negated {
                            write_integer(self.out, value, true);
                        } else {
                            self.expression(exponent, level::ATOM)?;
                        }
                    }
                }
            }
            NodeView::Rational(value) => {
                let root = match (small(value.numerator()), small(value.denominator())) {
                    (Some(1), Some(q)) if !negated => root_sign(q),
                    (Some(-1), Some(q)) if negated => root_sign(q),
                    _ => None,
                };
                if root == Some('√')
                    && is_minus_one(self.ctx, base, !self.reconstruct)?
                    && imaginary_unit_registered(self.ctx)
                {
                    // (-1)^(1/2) is the imaginary unit `I`.
                    self.out.push('ⅈ');
                } else if let Some(sign) = root {
                    self.out.push(sign);
                    self.expression(base, level::ATOM)?;
                } else {
                    self.expression(base, level::ATOM)?;
                    self.out.push_str("^(");
                    write_fraction(self.out, value, negated);
                    self.out.push(')');
                }
            }
            _ => {
                self.expression(base, level::ATOM)?;
                self.out.push('^');
                self.expression(exponent, level::ATOM)?;
            }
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
            Place::Item => level::GUARD,
            Place::LeftTerm => level::SUM,
            Place::RightTerm | Place::LeftFactor => level::PRODUCT,
            Place::RightFactor | Place::Exponent => level::POWER,
            Place::Base => level::ATOM,
        };
        let outer = std::mem::replace(&mut self.units, units::anywhere(self.ctx, e)?);
        let printed = self.expression(e, required);
        self.units = outer;
        printed
    }
}
