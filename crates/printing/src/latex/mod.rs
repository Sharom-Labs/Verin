//! LaTeX source: `\frac{x}{2} + \sqrt{2}`, `x^{2}`, `1 \quad \left(x \neq 0\right)`,
//! matrices as `\begin{pmatrix} a & b \\ c & d \end{pmatrix}`.

pub(crate) mod name;
mod notation;
mod special;

use verin_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView};

use crate::numbers::{small, write_integer, write_unsigned};
use crate::numeric_value::{self, Number};
use crate::operators::{Operator, Relation, classify, level};
use crate::structure::{
    Scratch, is_negative_term, is_reciprocal, number_sign, order_terms, resolve, split_product,
};
use crate::units;

pub(crate) fn write(ctx: &Ctx<'_>, e: Expr, out: &mut String) -> Result<(), Error> {
    Printer {
        ctx,
        out,
        scratch: Scratch::default(),
        scope: crate::bound::Scope::new(e),
        slots: Vec::new(),
        units: units::anywhere(ctx, e)?,
    }
    .expression(e, level::GUARD)
}

struct Printer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    out: &'c mut String,
    scratch: Scratch,
    scope: crate::bound::Scope<'w>,
    slots: Vec<String>,
    /// Whether the printed expression holds units at all.
    units: bool,
}

fn write_frac(out: &mut String, numerator: &Integer, denominator: &Integer, absolute: bool) {
    if !absolute && crate::numbers::is_negative(numerator) {
        out.push('-');
    }
    out.push_str("\\frac{");
    write_integer(out, numerator, true);
    out.push_str("}{");
    write_integer(out, denominator, true);
    out.push('}');
}

impl<'w> Printer<'_, 'w> {
    fn expression(&mut self, e: Expr, required: u8) -> Result<(), Error> {
        self.scope.visit(self.ctx)?;
        let (e, view) = resolve(self.ctx, e, true)?;
        if required > level::GUARD && self.level(&view)? < required {
            self.out.push_str("\\left(");
            self.node(e, view, level::GUARD)?;
            self.out.push_str("\\right)");
            Ok(())
        } else {
            self.node(e, view, required)
        }
    }

    fn level(&self, view: &NodeView<'w>) -> Result<u8, Error> {
        Ok(match view {
            NodeView::Integer(_) => match number_sign(view) {
                Some(true) => level::PRODUCT,
                _ => level::ATOM,
            },
            NodeView::Rational(_) => level::PRODUCT,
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
                Operator::Power if is_reciprocal(self.ctx, view, true)? => level::PRODUCT,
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

    fn node(&mut self, e: Expr, view: NodeView<'w>, required: u8) -> Result<(), Error> {
        match view {
            NodeView::Integer(value) => write_integer(self.out, value, false),
            NodeView::Rational(value) => {
                write_frac(self.out, value.numerator(), value.denominator(), false)
            }
            NodeView::Symbol(id) => name::write_symbol(self.ctx, id, &self.scope, self.out)?,
            NodeView::Function(id) => name::write_function(self.ctx, id, self.out)?,
            NodeView::Slot(index) => {
                if (index as usize) < self.slots.len() {
                    self.out
                        .push_str(&self.slots[self.slots.len() - 1 - index as usize]);
                } else {
                    self.out.push_str(r"\#");
                    write_unsigned(self.out, u64::from(index) + 1 - self.slots.len() as u64);
                }
            }
            NodeView::Lambda { arity, body } => {
                let names = self.scope.fresh(self.ctx, arity, &self.slots)?;
                self.out.push_str(r"\left(");
                if arity != 1 {
                    self.out.push('(');
                }
                self.out.push_str(&names.join(", "));
                if arity != 1 {
                    self.out.push(')');
                }
                self.out.push_str(r" \mapsto ");
                let depth = self.slots.len();
                self.slots.extend(names.into_iter().rev());
                self.expression(body, level::IMPLIES)?;
                self.slots.truncate(depth);
                self.out.push_str(r"\right)");
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments, required)?,
            NodeView::Apply { head, arguments } => {
                self.head(head, arguments.len())?;
                self.arguments(arguments)?;
            }
            NodeView::Guarded { value, conditions } => {
                self.expression(value, level::IMPLIES)?;
                self.out.push_str(" \\quad \\left(");
                self.joined(conditions, ", ", level::IMPLIES)?;
                self.out.push_str("\\right)");
            }
            NodeView::Operator {
                name: Some(label), ..
            } => {
                name::write_name(label, &Default::default(), false, self.out);
            }
            NodeView::Operator {
                name: None,
                formula,
            } => {
                self.out.push_str("\\operatorname{Operator}\\left(");
                self.expression(formula, level::GUARD)?;
                self.out.push_str("\\right)");
            }
            NodeView::Pending(_) => unreachable!("pending values are forced before printing"),
        }
        Ok(())
    }

    /// An applied head: `f'` or `\\partial_{1} f` for derivatives of a
    /// function.
    fn head(&mut self, head: Expr, arguments: usize) -> Result<(), Error> {
        let Some(partials) = crate::derivatives::partials(self.ctx, head)? else {
            return self.expression(head, level::ATOM);
        };
        if let Some(count) = partials.primes(arguments) {
            self.expression(partials.base, level::ATOM)?;
            if count <= 3 {
                self.out.extend(std::iter::repeat_n('\'', count));
            } else {
                self.out.push_str("^{(");
                write_unsigned(self.out, count as u64);
                self.out.push_str(")}");
            }
            return Ok(());
        }
        for &position in &partials.positions {
            self.out.push_str("\\partial_{");
            write_unsigned(self.out, position);
            self.out.push_str("} ");
        }
        self.expression(partials.base, level::ATOM)
    }

    #[cold]
    fn numeric(&mut self, value: Number) -> Result<(), Error> {
        let (option, precision) = match value {
            Number::Float(numerator, denominator, bits) => {
                self.out.push_str(r"\operatorname{Float}\left(");
                if denominator == Integer::ONE {
                    write_integer(self.out, &numerator, false);
                } else {
                    write_frac(self.out, &numerator, &denominator, false);
                }
                ("bits", bits)
            }
            Number::Approximation(source, option, amount) => {
                self.out.push_str(r"\operatorname{numeric}\left(");
                self.expression(source, level::GUARD)?;
                (option, amount)
            }
        };
        self.out.push_str(r",\mathrm{");
        self.out.push_str(option);
        self.out.push_str("}=");
        write_unsigned(self.out, precision);
        self.out.push_str(r"\right)");
        Ok(())
    }

    fn call(
        &mut self,
        e: Expr,
        function: FunctionId,
        arguments: &'w [Expr],
        required: u8,
    ) -> Result<(), Error> {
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
            self.out
                .push_str(r"\operatorname{incomplete}\left(\text{``");
            self.out.push_str(invocation.reason.label());
            self.out.push_str(r"''}, ");
            self.out.push_str(r"\operatorname{");
            for c in invocation.display_name().chars() {
                if c == '_' {
                    self.out.push('\\');
                }
                self.out.push(c);
            }
            self.out.push_str(r"}\left(");
            for (position, index) in invocation
                .display_inputs(self.ctx, false)?
                .into_iter()
                .enumerate()
            {
                if position != 0 {
                    self.out.push_str(", ");
                }
                if let Some(text) = invocation.input_text(self.ctx, index)? {
                    self.out.push_str(r"\text{``");
                    for c in text.chars() {
                        match c {
                            '\\' => self.out.push_str(r"\textbackslash{}"),
                            '~' => self.out.push_str(r"\textasciitilde{}"),
                            '^' => self.out.push_str(r"\textasciicircum{}"),
                            '#' | '$' | '%' | '&' | '_' | '{' | '}' => {
                                self.out.push('\\');
                                self.out.push(c);
                            }
                            c => self.out.push(c),
                        }
                    }
                    self.out.push_str("''}");
                } else {
                    self.expression(invocation.inputs[index], level::GUARD)?;
                }
            }
            self.out.push_str(r"\right)\right)");
            return Ok(());
        }
        if Some(function) == crate::one_line::series::head(self.ctx)
            && let Some(parts) = crate::one_line::series::parts(self.ctx, arguments)?
        {
            return self.grouped(required, |p| p.series(parts));
        }
        match crate::bound::view(self.ctx, e)? {
            Some(crate::bound::View::Fold {
                head,
                body,
                indices,
                over,
            }) => {
                return self.grouped(required, |p| {
                    p.fold_bounds(head, over, |p| p.expression(indices, level::GUARD))?;
                    p.out.push_str(r"\left(");
                    p.expression(body, level::GUARD)?;
                    p.out.push_str(r"\right)");
                    if head == "integral" && crate::bound::endpoint_pair(p.ctx, over)?.is_some() {
                        p.out.push_str(r"\,\mathrm{d}");
                        p.expression(indices, level::GUARD)?;
                    }
                    Ok(())
                });
            }
            Some(crate::bound::View::Outcome { problem, evidence }) => {
                return self.grouped(required, |p| {
                    p.out.push_str(r"\operatorname{NoLimit}\left(");
                    p.expression(problem, level::GUARD)?;
                    for &part in evidence {
                        p.out.push_str(", ");
                        p.expression(part, level::GUARD)?;
                    }
                    p.out.push_str(r"\right)");
                    Ok(())
                });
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
            let symbol = units::temperature_symbol(self.ctx, scale)?;
            self.out.push_str(r"\,{}^{\circ}\mathrm{");
            self.out.push_str(symbol.trim_start_matches('°'));
            self.out.push('}');
            return Ok(());
        }
        if self.units
            && let Some((value, _)) = units::kind(self.ctx, e)?
        {
            return self.expression(value, level::PRODUCT);
        }
        match (classify(function), arguments) {
            (Operator::Add, _) => self.sum(arguments),
            (Operator::Multiply, _) => self.product(arguments, false),
            (Operator::Power, [base, exponent]) => self.power_call(e, *base, *exponent),
            (Operator::Relation(relation), [left, right]) => {
                self.expression(*left, level::SUM)?;
                self.out.push_str(match relation {
                    Relation::Equal => " = ",
                    Relation::NotEqual => " \\neq ",
                    Relation::Less => " < ",
                    Relation::LessOrEqual => " \\leq ",
                    Relation::Greater => " > ",
                    Relation::GreaterOrEqual => " \\geq ",
                    Relation::Element => " \\in ",
                });
                self.expression(*right, level::SUM)
            }
            (Operator::And, [_, _, ..]) => self.joined(arguments, " \\wedge ", level::NOT),
            (Operator::Or, [_, _, ..]) => self.joined(arguments, " \\vee ", level::AND),
            (Operator::Not, [operand]) => {
                self.out.push_str("\\neg ");
                // Parenthesized unless atomic: `¬(x = 1)`, never `¬x = 1`.
                self.expression(*operand, level::ATOM)
            }
            (Operator::Implies, [left, right]) => {
                self.expression(*left, level::OR)?;
                self.out.push_str(" \\Rightarrow ");
                self.expression(*right, level::IMPLIES)
            }
            (Operator::True, []) => {
                self.out.push_str("\\text{true}");
                Ok(())
            }
            (Operator::False, []) => {
                self.out.push_str("\\text{false}");
                Ok(())
            }
            (Operator::Tuple, _) => self.arguments(arguments),
            (Operator::Other, [operand]) if function == BuiltinFunction::Magnitude.id() => {
                self.out.push_str("\\left|");
                self.expression(*operand, level::GUARD)?;
                self.out.push_str("\\right|");
                Ok(())
            }
            _ if self.units
                && units::may_have_units(self.ctx, e)?
                && let Some(name) = units::unit_name(self.ctx, e)? =>
            {
                // Units are upright.
                self.out.push_str("\\mathrm{");
                for piece in name.split_inclusive('_') {
                    if let Some(stem) = piece.strip_suffix('_') {
                        self.out.push_str(stem);
                        self.out.push_str(r"\_");
                    } else {
                        self.out.push_str(piece);
                    }
                }
                self.out.push('}');
                Ok(())
            }
            _ => self.other_call(function, arguments, required),
        }
    }

    /// `\begin{cases} 1 & \text{if } x \neq 0 \\ 0 & \text{otherwise} \end{cases}`.
    #[cold]
    #[inline(never)]
    fn piecewise(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        self.out.push_str("\\begin{cases}");
        for (index, pair) in arguments.as_chunks::<2>().0.iter().enumerate() {
            self.out.push_str(if index == 0 { " " } else { " \\\\ " });
            self.expression(pair[0], level::GUARD)?;
            if crate::piecewise::is_otherwise(self.ctx, pair[1])? {
                self.out.push_str(" & \\text{otherwise}");
            } else {
                self.out.push_str(" & \\text{if } ");
                self.expression(pair[1], level::IMPLIES)?;
            }
        }
        self.out.push_str(" \\end{cases}");
        Ok(())
    }

    /// Calls printed by their name: `matrix` as a matrix, the complex parts
    /// other than `abs` as `\overline{z}`, `\operatorname{Re}(z)`,
    /// `\operatorname{Im}(z)`, `\operatorname{sgn}(z)`, `\arg(z)`, others as
    /// named calls. One descriptor read decides, since every call printed
    /// asks.
    fn other_call(
        &mut self,
        function: FunctionId,
        arguments: &'w [Expr],
        required: u8,
    ) -> Result<(), Error> {
        if function == BuiltinFunction::Piecewise.id() {
            return self.piecewise(arguments);
        }
        let descriptor = name::descriptor(self.ctx, function)?;
        if let Some(value) = numeric_value::read(self.ctx, &descriptor.name, arguments)? {
            return self.numeric(value);
        }
        if descriptor.decorations.is_empty() {
            match (descriptor.name.as_str(), arguments) {
                ("vector_component", [value, index]) => {
                    self.expression(*value, level::ATOM)?;
                    self.out.push_str("_{");
                    self.expression(*index, level::SUM)?;
                    self.out.push('}');
                    return Ok(());
                }
                ("matrix_in_ring", [domain, body]) => {
                    self.expression(*body, level::ATOM)?;
                    self.out.push_str(r"\;\text{over}\;");
                    return self.expression(*domain, level::ATOM);
                }
                ("matrix", _) => {
                    return match crate::structure::matrix_rows(self.ctx, arguments)? {
                        Some(rows) => self.matrix(&rows),
                        None => self.named_call(descriptor, arguments),
                    };
                }
                ("symmetric_matrix", _) => {
                    return match crate::structure::packed_matrix_rows(self.ctx, arguments)? {
                        Some(rows) => self.matrix(&rows),
                        None => self.named_call(descriptor, arguments),
                    };
                }
                (op @ ("matrix_add" | "matrix_multiply"), [_, _]) => {
                    let (separator, binding) = if op == "matrix_add" {
                        (" + ", level::PRODUCT)
                    } else {
                        (r" \cdot ", level::POWER)
                    };
                    return self.grouped(required, |p| p.joined(arguments, separator, binding));
                }
                ("matrix_power", [base, exponent]) => {
                    return self.matrix_script(*base, Some(*exponent), "");
                }
                ("transpose", [base]) => return self.matrix_script(*base, None, r"\mathsf{T}"),
                ("inverse", [base]) => return self.matrix_script(*base, None, "-1"),
                ("entry", [base, row, column]) => {
                    self.out.push('{');
                    self.expression(*base, level::ATOM)?;
                    self.out.push_str("}_{");
                    self.joined(&[*row, *column], ", ", level::IMPLIES)?;
                    self.out.push('}');
                    return Ok(());
                }
                ("FiniteField", [size]) => {
                    self.out.push_str(r"\mathbb{F}_{");
                    self.expression(*size, level::GUARD)?;
                    self.out.push('}');
                    return Ok(());
                }
                ("PolynomialRing", [domain, label]) => {
                    if let Some(labels) = crate::rings::read_labels(self.ctx, *label)? {
                        self.expression(*domain, level::ATOM)?;
                        self.out.push_str(r"\left[");
                        for (i, label) in labels.iter().enumerate() {
                            if i != 0 {
                                self.out.push_str(", ");
                            }
                            name::write_name(label, &Default::default(), false, self.out);
                        }
                        self.out.push_str(r"\right]");
                        return Ok(());
                    }
                }
                ("Interval", &[start, end, left, right]) => {
                    return self.interval([start, end, left, right]);
                }
                ("ComplexInterval", &[real, imaginary]) => return self.rectangle(real, imaginary),
                ("FiniteSet", _) => return self.finite_set(arguments),
                ("union", [_, _, ..]) => {
                    return self.grouped(required, |p| {
                        p.joined(arguments, r" \cup ", level::RELATION)
                    });
                }
                ("ImageSet", [element, variables @ ..]) => {
                    return self.image_set(*element, variables);
                }
                (name @ ("sum" | "product" | "integral"), [lambda, over, ..]) => {
                    if let NodeView::Lambda { arity: 1, body } = self.ctx.view(*lambda)? {
                        return self.grouped(required, |p| {
                            let names = p.scope.fresh(p.ctx, 1, &p.slots)?;
                            p.fold_bounds(name, *over, |p| {
                                p.out.push_str(&names[0]);
                                Ok(())
                            })?;
                            p.out.push_str(r"\left(");
                            let differential = (name == "integral"
                                && crate::bound::endpoint_pair(p.ctx, *over)?.is_some())
                            .then(|| names[0].clone());
                            p.slots.extend(names);
                            p.expression(body, level::GUARD)?;
                            p.slots.pop();
                            p.out.push_str(r"\right)");
                            if let Some(name) = differential {
                                p.out.push_str(r"\,\mathrm{d}");
                                p.out.push_str(&name);
                            }
                            Ok(())
                        });
                    }
                    if name == "integral" {
                        return self.grouped(required, |p| p.integral(*lambda, *over));
                    }
                }
                ("limit", [_, _, _] | [_, _, _, _]) => {
                    return self.grouped(required, |p| p.limit(arguments));
                }
                ("factorial", [operand]) => {
                    return self.grouped(required, |p| {
                        p.expression(*operand, level::ATOM)?;
                        p.out.push('!');
                        Ok(())
                    });
                }
                ("conjugate", [operand]) => {
                    self.out.push_str("\\overline{");
                    self.expression(*operand, level::GUARD)?;
                    self.out.push('}');
                    return Ok(());
                }
                _ => {}
            }
        }
        self.named_call(descriptor, arguments)
    }

    fn named_call(
        &mut self,
        descriptor: &verin_kernel::FunctionDescriptor,
        arguments: &'w [Expr],
    ) -> Result<(), Error> {
        if descriptor.name == "arctan_xy"
            && descriptor.decorations.is_empty()
            && let [x, y] = arguments
        {
            self.out.push_str(r"\arctan\left(x=");
            let start = self.out.len();
            self.expression(*x, level::IMPLIES)?;
            let end = self.out.len();
            self.out.push_str(", y=");
            if x == y {
                self.out.extend_from_within(start..end);
            } else {
                self.expression(*y, level::IMPLIES)?;
            }
            self.out.push_str(r"\right)");
            return Ok(());
        }
        name::write_head(descriptor, self.out)?;
        if descriptor.arity != Some(0) || !arguments.is_empty() {
            self.arguments(arguments)?;
        }
        Ok(())
    }

    /// `\begin{pmatrix} a & b \\ c & d \end{pmatrix}`.
    fn matrix(&mut self, rows: &[impl AsRef<[Expr]>]) -> Result<(), Error> {
        self.out.push_str("\\begin{pmatrix}");
        for (index, row) in rows.iter().enumerate() {
            self.out.push_str(if index == 0 { " " } else { " \\\\ " });
            self.joined(row.as_ref(), " & ", level::IMPLIES)?;
        }
        self.out.push_str(" \\end{pmatrix}");
        Ok(())
    }

    fn arguments(&mut self, arguments: &[Expr]) -> Result<(), Error> {
        self.out.push_str("\\left(");
        self.joined(arguments, ", ", level::IMPLIES)?;
        self.out.push_str("\\right)");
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
        let range = order_terms(self.ctx, terms, true, &mut self.scratch)?;
        for index in range.clone() {
            let term = self.scratch.terms[index].1;
            if index == range.start {
                self.expression(term, level::PRODUCT)?;
            } else if is_negative_term(self.ctx, term, true)? {
                self.out.push_str(" - ");
                let (_, view) = resolve(self.ctx, term, true)?;
                match view {
                    NodeView::Integer(value) => write_integer(self.out, value, true),
                    NodeView::Rational(value) => {
                        write_frac(self.out, value.numerator(), value.denominator(), true)
                    }
                    NodeView::Call { arguments: [], .. } => self.out.push_str("\\infty"),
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

    /// True when `factor` prints starting with a digit, so juxtaposition
    /// would merge it with the number before: `2 \cdot 3^{x}`.
    fn starts_with_digit(&self, factor: Expr) -> Result<bool, Error> {
        let (_, view) = resolve(self.ctx, factor, true)?;
        Ok(match view {
            NodeView::Integer(_) => true,
            NodeView::Call {
                function,
                arguments: [base, _],
            } if classify(function) == Operator::Power => {
                matches!(resolve(self.ctx, *base, true)?.1, NodeView::Integer(_))
                    && self.root_index(factor)?.is_none()
            }
            _ => false,
        })
    }

    fn root_index(&self, power: Expr) -> Result<Option<i64>, Error> {
        let (_, view) = resolve(self.ctx, power, true)?;
        if let NodeView::Call {
            arguments: [_, exponent],
            ..
        } = view
            && let NodeView::Rational(value) = resolve(self.ctx, *exponent, true)?.1
            && matches!(small(value.numerator()), Some(1 | -1))
        {
            return Ok(small(value.denominator()));
        }
        Ok(None)
    }

    fn product(&mut self, factors: &[Expr], absolute: bool) -> Result<(), Error> {
        let product = split_product(self.ctx, factors, true, &mut self.scratch)?;
        if product.negative && !absolute {
            self.out.push('-');
        }
        let fraction = product.has_denominator();
        if fraction {
            self.out.push_str("\\frac{");
        }
        if product.numerator_count() == 0 {
            self.out.push('1');
        }
        let grouped = !fraction || product.numerator_count() > 1;
        let mut first = true;
        if let Some(coefficient) = product.numerator_coefficient {
            write_integer(self.out, coefficient, true);
            first = false;
        }
        for index in product.numerator.clone() {
            let factor = self.scratch.factors[index];
            if !first {
                let separator = if self.starts_with_digit(factor)? {
                    " \\cdot "
                } else {
                    " "
                };
                self.out.push_str(separator);
            }
            first = false;
            self.expression(factor, if grouped { level::POWER } else { level::GUARD })?;
        }
        if fraction {
            self.out.push_str("}{");
            let grouped = product.denominator_count() > 1;
            let mut first = true;
            if let Some(coefficient) = product.denominator_coefficient {
                write_integer(self.out, coefficient, true);
                first = false;
            }
            for index in product.denominator.clone() {
                let factor = self.scratch.factors[index];
                if !first {
                    let separator = if self.starts_with_digit(factor)? {
                        " \\cdot "
                    } else {
                        " "
                    };
                    self.out.push_str(separator);
                }
                first = false;
                self.reciprocal(factor, grouped)?;
            }
            self.out.push('}');
        }
        self.scratch.factors.truncate(product.numerator.start);
        Ok(())
    }

    fn reciprocal(&mut self, factor: Expr, grouped: bool) -> Result<(), Error> {
        let (_, view) = resolve(self.ctx, factor, true)?;
        let NodeView::Call {
            arguments: [base, exponent],
            ..
        } = view
        else {
            unreachable!("reciprocal factors are powers")
        };
        let (_, exponent_view) = resolve(self.ctx, *exponent, true)?;
        if matches!(exponent_view, NodeView::Integer(n) if small(n) == Some(-1)) {
            return self.expression(*base, if grouped { level::POWER } else { level::GUARD });
        }
        self.power(*base, *exponent, true)
    }

    fn power_call(&mut self, e: Expr, base: Expr, exponent: Expr) -> Result<(), Error> {
        let (exponent, view) = resolve(self.ctx, exponent, true)?;
        if number_sign(&view) == Some(true) {
            self.product(std::slice::from_ref(&e), false)
        } else {
            self.power_resolved(base, exponent, view, false)
        }
    }

    fn power(&mut self, base: Expr, exponent: Expr, negated: bool) -> Result<(), Error> {
        let (exponent, view) = resolve(self.ctx, exponent, true)?;
        self.power_resolved(base, exponent, view, negated)
    }

    fn power_resolved(
        &mut self,
        base: Expr,
        exponent: Expr,
        view: NodeView<'w>,
        negated: bool,
    ) -> Result<(), Error> {
        if let NodeView::Rational(value) = view {
            let index = match (small(value.numerator()), small(value.denominator())) {
                (Some(1), Some(q)) if !negated => Some(q),
                (Some(-1), Some(q)) if negated => Some(q),
                _ => None,
            };
            if let Some(index) = index {
                if index == 2
                    && !negated
                    && crate::one_line::is_imaginary_unit(self.ctx, &[base, exponent])?
                {
                    self.out.push_str(r"\mathrm{i}");
                    return Ok(());
                }

                self.out.push_str("\\sqrt");
                if index != 2 {
                    self.out.push('[');
                    write_unsigned(self.out, index.unsigned_abs());
                    self.out.push(']');
                }
                self.out.push('{');
                self.expression(base, level::GUARD)?;
                self.out.push('}');
                return Ok(());
            }
        }
        self.expression(base, level::ATOM)?;
        self.out.push_str("^{");
        match view {
            NodeView::Integer(value) => write_integer(self.out, value, negated),
            NodeView::Rational(value) if negated => {
                write_frac(self.out, value.numerator(), value.denominator(), true)
            }
            _ => self.expression(exponent, level::GUARD)?,
        }
        self.out.push('}');
        Ok(())
    }
}
