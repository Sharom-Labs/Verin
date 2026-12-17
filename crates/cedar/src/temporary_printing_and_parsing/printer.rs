//! TEMPORARY: a small printer for the one-line, code, and LaTeX forms. See
//! the module note in `mod.rs`.

use cedar_kernel::{BuiltinFunction, Ctx, Error, Expr, FunctionId, Integer, NodeView, Rational};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    Line,
    Code,
    Latex,
}

// Binding strength, tightest last.
const LOGIC: u8 = 0;
const RELATION: u8 = 1;
const SUM: u8 = 2;
const PRODUCT: u8 = 3;
const POWER: u8 = 4;
const ATOM: u8 = 5;

struct Piece {
    text: String,
    precedence: u8,
}

fn piece(text: String, precedence: u8) -> Piece {
    Piece { text, precedence }
}

pub(super) struct Printer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    form: Form,
}

impl<'c, 'w> Printer<'c, 'w> {
    pub(super) fn new(ctx: &'c Ctx<'w>, form: Form) -> Printer<'c, 'w> {
        Printer { ctx, form }
    }

    /// The whole expression. In code form a lone number is wrapped, so
    /// Python sees an expression rather than an `int`.
    pub(super) fn top(&self, e: Expr) -> Result<String, Error> {
        if let (Form::Code, NodeView::Integer(value)) = (self.form, self.ctx.view(e)?) {
            return Ok(format!("Integer({})", value.to_decimal()));
        }
        Ok(self.piece(e)?.text)
    }

    fn piece(&self, e: Expr) -> Result<Piece, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(value) => self.integer(value),
            NodeView::Rational(value) => self.rational(value),
            NodeView::Symbol(id) => {
                let definition = self.ctx.symbol_definition(id)?;
                let name = match definition.fresh {
                    Some(origin) => format!("fresh{}", origin.local_index),
                    None => definition.name.to_string(),
                };
                piece(name, ATOM)
            }
            NodeView::Function(id) => piece(self.function_name(id), ATOM),
            NodeView::Slot(index) => piece(format!("#{index}"), ATOM),
            NodeView::Lambda { arity, body } => {
                piece(format!("Lambda({arity}, {})", self.piece(body)?.text), ATOM)
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(function, arguments)?,
            NodeView::Apply { head, arguments } => {
                let head = self.wrap(self.piece(head)?, ATOM);
                piece(format!("{head}{}", self.arguments(arguments)?), ATOM)
            }
            NodeView::Guarded { value, conditions } => self.guarded(value, conditions)?,
            NodeView::Pending(_) => self.piece(self.ctx.force(e)?)?,
        })
    }

    fn integer(&self, value: &Integer) -> Piece {
        let precedence = if value.signum() < 0 { PRODUCT } else { ATOM };
        piece(value.to_decimal(), precedence)
    }

    fn rational(&self, value: &Rational) -> Piece {
        let (numerator, denominator) = (value.numerator(), value.denominator());
        match self.form {
            Form::Line => piece(
                format!("{}/{}", numerator.to_decimal(), denominator.to_decimal()),
                PRODUCT,
            ),
            Form::Code => piece(
                format!(
                    "Rational({}, {})",
                    numerator.to_decimal(),
                    denominator.to_decimal()
                ),
                ATOM,
            ),
            Form::Latex => {
                let fraction = format!(
                    "\\frac{{{}}}{{{}}}",
                    numerator.abs().to_decimal(),
                    denominator.to_decimal()
                );
                if numerator.signum() < 0 {
                    piece(format!("-{fraction}"), PRODUCT)
                } else {
                    piece(fraction, ATOM)
                }
            }
        }
    }

    fn function_name(&self, id: FunctionId) -> String {
        self.ctx
            .registry()
            .function_descriptor(id)
            .map_or_else(|| "unknown_function".to_string(), |d| d.name.clone())
    }

    fn wrap(&self, piece: Piece, minimum: u8) -> String {
        if piece.precedence >= minimum {
            piece.text
        } else if self.form == Form::Latex {
            format!("\\left({}\\right)", piece.text)
        } else {
            format!("({})", piece.text)
        }
    }

    /// The left side of a method call in code form (`Integer(1).assume(...)`).
    fn receiver(&self, e: Expr) -> Result<String, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(value) if self.form == Form::Code => {
                format!("Integer({})", value.to_decimal())
            }
            _ => self.wrap(self.piece(e)?, ATOM),
        })
    }

    fn arguments(&self, arguments: &[Expr]) -> Result<String, Error> {
        let mut parts = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            parts.push(self.piece(argument)?.text);
        }
        Ok(if self.form == Form::Latex {
            format!("\\left({}\\right)", parts.join(", "))
        } else {
            format!("({})", parts.join(", "))
        })
    }

    fn call(&self, function: FunctionId, arguments: &[Expr]) -> Result<Piece, Error> {
        use BuiltinFunction::*;
        let is = |builtin: BuiltinFunction| function == builtin.id();
        if is(Add) {
            return self.sum(arguments);
        }
        if is(Multiply) {
            return self.signed_product(arguments);
        }
        if let (true, [base, exponent]) = (is(Power), arguments) {
            return self.power(*base, *exponent);
        }
        if is(True) || is(False) {
            let name = if is(True) { "true" } else { "false" };
            return Ok(piece(
                match self.form {
                    Form::Line => name.to_string(),
                    Form::Code => format!("Condition.{name}"),
                    Form::Latex => format!("\\mathrm{{{name}}}"),
                },
                ATOM,
            ));
        }
        let relations = [
            (Equal, "=", "equal_to", "="),
            (NotEqual, "≠", "not_equal_to", "\\neq"),
            (Less, "<", "", "<"),
            (LessOrEqual, "≤", "", "\\leq"),
            (Greater, ">", "", ">"),
            (GreaterOrEqual, "≥", "", "\\geq"),
            (Element, "∈", "", "\\in"),
        ];
        for (builtin, line, method, latex) in relations {
            if let (true, [left, right]) = (is(builtin), arguments) {
                return self.relation(*left, *right, line, method, latex);
            }
        }
        for (builtin, line, code, latex) in [(And, "∧", "&", "\\land"), (Or, "∨", "|", "\\lor")]
        {
            if is(builtin) {
                let symbol = match self.form {
                    Form::Line => line,
                    Form::Code => code,
                    Form::Latex => latex,
                };
                let mut parts = Vec::with_capacity(arguments.len());
                for &argument in arguments {
                    let minimum = if self.form == Form::Code {
                        ATOM
                    } else {
                        RELATION
                    };
                    parts.push(self.wrap(self.piece(argument)?, minimum));
                }
                return Ok(piece(parts.join(&format!(" {symbol} ")), LOGIC));
            }
        }
        if let (true, [operand]) = (is(Not), arguments) {
            let symbol = match self.form {
                Form::Line => "¬",
                Form::Code => "~",
                Form::Latex => "\\lnot ",
            };
            let operand = self.wrap(self.piece(*operand)?, ATOM);
            return Ok(piece(format!("{symbol}{operand}"), POWER));
        }
        let name = self.function_name(function);
        let name = if self.form == Form::Latex {
            format!("\\operatorname{{{name}}}")
        } else {
            name
        };
        Ok(piece(format!("{name}{}", self.arguments(arguments)?), ATOM))
    }

    fn relation(
        &self,
        left: Expr,
        right: Expr,
        line: &str,
        method: &str,
        latex: &str,
    ) -> Result<Piece, Error> {
        if self.form == Form::Code {
            let right = self.piece(right)?.text;
            return Ok(if method.is_empty() {
                let left = self.piece(left)?.text;
                let name = self.function_name(self.relation_id(line));
                piece(format!("{name}({left}, {right})"), ATOM)
            } else {
                piece(format!("{}.{method}({right})", self.receiver(left)?), ATOM)
            });
        }
        let symbol = if self.form == Form::Line { line } else { latex };
        let left = self.wrap(self.piece(left)?, SUM);
        let right = self.wrap(self.piece(right)?, SUM);
        Ok(piece(format!("{left} {symbol} {right}"), RELATION))
    }

    fn relation_id(&self, line: &str) -> FunctionId {
        use BuiltinFunction::*;
        match line {
            "<" => Less.id(),
            "≤" => LessOrEqual.id(),
            ">" => Greater.id(),
            "≥" => GreaterOrEqual.id(),
            _ => Element.id(),
        }
    }

    fn guarded(&self, value: Expr, conditions: &[Expr]) -> Result<Piece, Error> {
        let mut parts = Vec::with_capacity(conditions.len());
        for &condition in conditions {
            parts.push(self.piece(condition)?.text);
        }
        let conditions = parts.join(", ");
        Ok(match self.form {
            Form::Line => piece(
                format!("{}  ({conditions})", self.piece(value)?.text),
                LOGIC,
            ),
            Form::Code => piece(
                format!("{}.assume({conditions})", self.receiver(value)?),
                ATOM,
            ),
            Form::Latex => piece(
                format!("{} \\quad ({conditions})", self.piece(value)?.text),
                LOGIC,
            ),
        })
    }

    fn sum(&self, terms: &[Expr]) -> Result<Piece, Error> {
        // Numbers last, as in `x² + 1/2`.
        let mut ordered = Vec::with_capacity(terms.len());
        let mut numbers = Vec::new();
        for &term in terms {
            match self.ctx.view(term)? {
                NodeView::Integer(_) | NodeView::Rational(_) => numbers.push(term),
                _ => ordered.push(term),
            }
        }
        ordered.extend(numbers);
        let mut signed = Vec::with_capacity(ordered.len());
        for term in ordered {
            signed.push(self.signed(term)?);
        }
        // Lead with a positive term where there is one: `x² - 3·y`.
        if let Some(first) = signed.iter().position(|(negative, _)| !negative) {
            let term = signed.remove(first);
            signed.insert(0, term);
        }
        let mut text = String::new();
        for (index, (negative, magnitude)) in signed.into_iter().enumerate() {
            let magnitude = self.wrap(magnitude, PRODUCT);
            match (index, negative) {
                (0, false) => {}
                (0, true) => text.push('-'),
                (_, false) => text.push_str(" + "),
                (_, true) => text.push_str(" - "),
            }
            text.push_str(&magnitude);
        }
        Ok(piece(text, SUM))
    }

    fn signed_product(&self, factors: &[Expr]) -> Result<Piece, Error> {
        let (negative, magnitude) = self.signed_factors(factors)?;
        Ok(if negative {
            piece(format!("-{}", self.wrap(magnitude, PRODUCT)), PRODUCT)
        } else {
            magnitude
        })
    }

    /// Splits a leading minus sign off a term: `(true, x)` for `-x`.
    fn signed(&self, term: Expr) -> Result<(bool, Piece), Error> {
        Ok(match self.ctx.view(term)? {
            NodeView::Integer(value) if value.signum() < 0 => (true, self.integer(&value.abs())),
            NodeView::Rational(value) if value.numerator().signum() < 0 => {
                (true, self.rational(&value.negate()))
            }
            NodeView::Call {
                function,
                arguments,
            } if function == BuiltinFunction::Multiply.id() => self.signed_factors(arguments)?,
            _ => (false, self.piece(term)?),
        })
    }

    fn signed_factors(&self, factors: &[Expr]) -> Result<(bool, Piece), Error> {
        let (coefficient, rest) = match factors.split_first() {
            Some((&first, rest)) => match self.ctx.view(first)? {
                NodeView::Integer(value) => (Some(Rational::from_integer(value.clone())), rest),
                NodeView::Rational(value) => (Some(value.clone()), rest),
                _ => (None, factors),
            },
            None => (None, factors),
        };
        let negative = coefficient
            .as_ref()
            .is_some_and(|c| c.numerator().signum() < 0);
        let coefficient = coefficient.map(|c| if negative { c.negate() } else { c });
        Ok((negative, self.product(coefficient, rest)?))
    }

    /// A product of a positive coefficient and factors, with factors of
    /// negative integer exponent moved under a fraction bar.
    fn product(&self, coefficient: Option<Rational>, factors: &[Expr]) -> Result<Piece, Error> {
        let mut numerator: Vec<Piece> = Vec::new();
        let mut denominator: Vec<Piece> = Vec::new();
        if let Some(coefficient) = coefficient {
            if coefficient.numerator() != &Integer::ONE {
                numerator.push(self.integer(coefficient.numerator()));
            }
            if coefficient.denominator() != &Integer::ONE {
                denominator.push(self.integer(coefficient.denominator()));
            }
        }
        for &factor in factors {
            match self.reciprocal_power(factor)? {
                Some(part) => denominator.push(part),
                None => numerator.push(self.piece(factor)?),
            }
        }
        if denominator.is_empty() && numerator.len() == 1 {
            return Ok(numerator.pop().expect("one factor"));
        }
        let top = self.join_factors(numerator);
        if denominator.is_empty() {
            return Ok(piece(top, PRODUCT));
        }
        let several = denominator.len() > 1;
        let bottom = self.join_factors(denominator);
        let top = if top.is_empty() { "1".to_string() } else { top };
        Ok(match self.form {
            Form::Latex => piece(format!("\\frac{{{top}}}{{{bottom}}}"), ATOM),
            _ if several => piece(format!("{top}/({bottom})"), PRODUCT),
            _ => piece(format!("{top}/{bottom}"), PRODUCT),
        })
    }

    /// For a factor `b^(-k)` with `k` a positive integer, the piece for `b^k`.
    fn reciprocal_power(&self, factor: Expr) -> Result<Option<Piece>, Error> {
        match self.ctx.view(factor)? {
            NodeView::Call {
                function,
                arguments: &[base, exponent],
            } if function == BuiltinFunction::Power.id() => self.reciprocal(base, exponent),
            _ => Ok(None),
        }
    }

    /// For `base^exponent` with `exponent` a negative integer `-k`, the
    /// piece for `base^k`.
    fn reciprocal(&self, base: Expr, exponent: Expr) -> Result<Option<Piece>, Error> {
        let NodeView::Integer(value) = self.ctx.view(exponent)? else {
            return Ok(None);
        };
        if value.signum() >= 0 {
            return Ok(None);
        }
        let magnitude = value.abs();
        if magnitude == Integer::ONE {
            return Ok(Some(self.piece(base)?));
        }
        Ok(Some(
            self.power_piece(self.piece(base)?, self.integer(&magnitude)),
        ))
    }

    fn join_factors(&self, parts: Vec<Piece>) -> String {
        let separator = match self.form {
            Form::Line => "·",
            Form::Code => "*",
            Form::Latex => " \\cdot ",
        };
        parts
            .into_iter()
            .map(|part| self.wrap(part, PRODUCT + 1))
            .collect::<Vec<_>>()
            .join(separator)
    }

    fn power(&self, base: Expr, exponent: Expr) -> Result<Piece, Error> {
        if let Some(reciprocal) = self.reciprocal(base, exponent)? {
            return Ok(match self.form {
                Form::Latex => piece(format!("\\frac{{1}}{{{}}}", reciprocal.text), ATOM),
                _ => piece(format!("1/{}", self.wrap(reciprocal, POWER)), PRODUCT),
            });
        }
        Ok(self.power_piece(self.piece(base)?, self.piece(exponent)?))
    }

    fn power_piece(&self, base: Piece, exponent: Piece) -> Piece {
        let base = self.wrap(base, ATOM);
        let text = match self.form {
            Form::Line => match superscript(&exponent.text) {
                Some(raised) => format!("{base}{raised}"),
                None => format!("{base}^{}", self.wrap(exponent, ATOM)),
            },
            Form::Code => format!("{base}**{}", self.wrap(exponent, ATOM)),
            Form::Latex => format!("{base}^{{{}}}", exponent.text),
        };
        piece(text, POWER)
    }
}

/// Superscript digits for an integer exponent, such as `²` or `⁻¹`.
fn superscript(text: &str) -> Option<String> {
    const DIGITS: [char; 10] = ['⁰', '¹', '²', '³', '⁴', '⁵', '⁶', '⁷', '⁸', '⁹'];
    text.chars()
        .map(|c| match c {
            '-' => Some('⁻'),
            _ => c.to_digit(10).map(|d| DIGITS[d as usize]),
        })
        .collect()
}
