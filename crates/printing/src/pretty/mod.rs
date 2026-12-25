//! Two-dimensional expression rendering. The layout never reparses text:
//! signs, grouping, binders and entries come from the same tree as `str`.

mod alphabet;
mod layout;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, Integer, NodeView};

use crate::numbers::{is_negative, small, write_integer};
use crate::operators::{Operator, Relation, classify, level};
use crate::structure::{
    Scratch, is_negative_term, is_reciprocal, number_sign, order_terms, resolve, split_product,
};

use alphabet::Alphabet;
use layout::Layout as L;

pub(crate) fn write(ctx: &Ctx<'_>, e: Expr, out: &mut String, ascii: bool) -> Result<(), Error> {
    Printer {
        ctx,
        alphabet: if ascii {
            Alphabet::Ascii
        } else {
            Alphabet::Unicode
        },
        scratch: Scratch::default(),
        scope: crate::bound::Scope::new(e),
        slots: Vec::new(),
        units: crate::units::anywhere(ctx, e)?,
    }
    .expression(e, level::GUARD)?
    .write(out);
    Ok(())
}

struct Printer<'c, 'w> {
    ctx: &'c Ctx<'w>,
    alphabet: Alphabet,
    scratch: Scratch,
    scope: crate::bound::Scope<'w>,
    slots: Vec<String>,
    units: bool,
}

fn integer(value: &Integer, absolute: bool) -> L {
    let mut s = String::new();
    write_integer(&mut s, value, absolute);
    L::text(s)
}

impl<'w> Printer<'_, 'w> {
    fn matrix(&mut self, rows: Vec<impl AsRef<[Expr]>>) -> Result<L, Error> {
        let cells = rows
            .into_iter()
            .map(|row| {
                row.as_ref()
                    .iter()
                    .map(|&cell| self.expression(cell, level::GUARD))
                    .collect()
            })
            .collect::<Result<_, Error>>()?;
        Ok(L::grid(cells).fenced(
            self.alphabet
                .choose(["[", "⎡", "⎢", "⎣"], ["[", "[", "|", "["]),
            self.alphabet
                .choose(["]", "⎤", "⎥", "⎦"], ["]", "]", "|", "]"]),
        ))
    }

    fn expression(&mut self, e: Expr, required: u8) -> Result<L, Error> {
        self.scope.visit(self.ctx)?;
        let (e, view) = resolve(self.ctx, e, true)?;
        let binding = match &view {
            NodeView::Guarded { .. } => level::GUARD,
            NodeView::Integer(_) | NodeView::Rational(_) if number_sign(&view) == Some(true) => {
                level::PRODUCT
            }
            NodeView::Call { function, .. } if *function == B::NegativeInfinity.id() => {
                level::PRODUCT
            }
            NodeView::Call { function, .. } => match classify(*function) {
                Operator::Add => level::SUM,
                Operator::Multiply => level::PRODUCT,
                Operator::Power => level::POWER,
                Operator::Relation(_) => level::RELATION,
                Operator::And => level::AND,
                Operator::Or => level::OR,
                Operator::Not => level::NOT,
                Operator::Implies => level::IMPLIES,
                _ => level::ATOM,
            },
            _ => level::ATOM,
        };
        let layout = match view {
            NodeView::Rational(q) => {
                let fraction = L::fraction(
                    self.alphabet,
                    integer(q.numerator(), true),
                    integer(q.denominator(), true),
                );
                if is_negative(q.numerator()) {
                    self.alphabet.prefix("-", fraction)
                } else {
                    fraction
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => self.call(e, function, arguments)?,
            NodeView::Apply { head, arguments } => {
                let head = if let Some(partials) = crate::derivatives::partials(self.ctx, head)? {
                    // Applied derivatives have a useful prime/partial spelling.
                    let mut text = String::new();
                    if let Some(count) = partials.primes(arguments.len()) {
                        crate::one_line::write_with_scope(
                            self.ctx,
                            partials.base,
                            &mut text,
                            &self.scope,
                            &self.slots,
                            false,
                        )?;
                        crate::derivatives::write_primes(count, &mut text);
                    } else {
                        for &position in &partials.positions {
                            text.push('∂');
                            crate::numbers::write_unsigned_mapped(
                                &mut text,
                                position,
                                crate::names::subscript_digit,
                            );
                        }
                        crate::one_line::write_with_scope(
                            self.ctx,
                            partials.base,
                            &mut text,
                            &self.scope,
                            &self.slots,
                            false,
                        )?;
                    }
                    self.alphabet.text(text)
                } else {
                    self.expression(head, level::ATOM)?
                };
                L::line([
                    head,
                    self.list(arguments, ", ", level::IMPLIES)?
                        .parens(self.alphabet),
                ])
            }
            NodeView::Guarded { value, conditions } => L::line([
                self.expression(value, level::IMPLIES)?,
                self.alphabet.text("  "),
                self.list(conditions, ", ", level::IMPLIES)?
                    .parens(self.alphabet),
            ]),
            NodeView::Slot(index) if (index as usize) < self.slots.len() => self
                .alphabet
                .text(self.slots[self.slots.len() - 1 - index as usize].clone()),
            NodeView::Lambda { arity, body } => {
                let names = self.scope.fresh(self.ctx, arity, &self.slots)?;
                let head = names.join(", ");
                let depth = self.slots.len();
                self.slots.extend(names.into_iter().rev());
                let body = self.expression(body, level::IMPLIES)?;
                self.slots.truncate(depth);
                L::line([
                    self.alphabet.text(if arity == 1 {
                        head
                    } else {
                        format!("({head})")
                    }),
                    self.alphabet.text(" ↦ "),
                    body,
                ])
                .parens(self.alphabet)
            }
            NodeView::Operator {
                name: None,
                formula,
            } => self.alphabet.prefix(
                "Operator",
                self.expression(formula, level::IMPLIES)?
                    .parens(self.alphabet),
            ),
            _ => self.one_line(e)?,
        };
        Ok(if binding < required {
            layout.parens(self.alphabet)
        } else {
            layout
        })
    }

    fn one_line(&self, e: Expr) -> Result<L, Error> {
        let mut text = String::new();
        crate::one_line::write_with_scope(self.ctx, e, &mut text, &self.scope, &self.slots, false)?;
        Ok(self.alphabet.text(text))
    }

    fn list(&mut self, args: &[Expr], separator: &str, required: u8) -> Result<L, Error> {
        let mut pieces = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            if i > 0 {
                pieces.push(self.alphabet.text(separator));
            }
            pieces.push(self.expression(arg, required)?);
        }
        Ok(L::line(pieces))
    }

    fn call(&mut self, e: Expr, function: FunctionId, args: &'w [Expr]) -> Result<L, Error> {
        if verin_incomplete::view(self.ctx, e, function, args)?.is_some() {
            return self.one_line(e);
        }
        match crate::bound::view(self.ctx, e)? {
            Some(crate::bound::View::Fold {
                head,
                body,
                indices,
                over,
            }) => {
                let index = self.expression(indices, level::GUARD)?;
                let body = self.expression(body, level::GUARD)?;
                return self.fold(head, index, over, body);
            }
            Some(crate::bound::View::Outcome { .. }) => return self.one_line(e),
            None => {}
        }
        if self.units && crate::units::may_have_units(self.ctx, e)? {
            // Keep unit brackets and display quantities as in the one-line
            // form, but allow surrounding calls, sums and matrices to lay out.
            let unit = crate::units::is_unit_factor(self.ctx, e)?
                || crate::units::display(self.ctx, e)?.is_some()
                || crate::units::kind(self.ctx, e)?.is_some()
                || (function == B::Multiply.id()
                    && crate::units::split_units(self.ctx, args)?.is_some());
            if unit {
                return self.one_line(e);
            }
        }
        if let [lambda, over, ..] = args
            && let Some(head @ ("sum" | "product" | "integral")) = self
                .ctx
                .registry()
                .function_descriptor(function)
                .map(|d| d.name.as_str())
            && let NodeView::Lambda { arity: 1, body } = self.ctx.view(*lambda)?
        {
            let names = self.scope.fresh(self.ctx, 1, &self.slots)?;
            let index = self.alphabet.text(&names[0]);
            self.slots.extend(names);
            let body = self.expression(body, level::GUARD)?;
            self.slots.pop();
            return self.fold(head, index, *over, body);
        }
        match (classify(function), args) {
            (Operator::Add, _) => self.sum(args),
            (Operator::Multiply, _) => self.product(args, false),
            (Operator::Power, [base, exponent]) => {
                if crate::one_line::is_imaginary_unit(self.ctx, args)? {
                    Ok(self.alphabet.text("ⅈ"))
                } else if is_reciprocal(self.ctx, &self.ctx.view(e)?, true)? {
                    self.product(&[e], false)
                } else {
                    self.power(*base, *exponent, false)
                }
            }
            (Operator::Relation(relation), _) => self.list(
                args,
                match relation {
                    Relation::Equal => " = ",
                    Relation::NotEqual => " ≠ ",
                    Relation::Less => " < ",
                    Relation::LessOrEqual => " ≤ ",
                    Relation::Greater => " > ",
                    Relation::GreaterOrEqual => " ≥ ",
                    Relation::Element => " ∈ ",
                },
                level::SUM,
            ),
            (Operator::And, [_, _, ..]) => self.list(args, " ∧ ", level::NOT),
            (Operator::Or, [_, _, ..]) => self.list(args, " ∨ ", level::AND),
            (Operator::Not, [arg]) => Ok(self
                .alphabet
                .prefix("¬", self.expression(*arg, level::ATOM)?)),
            (Operator::Implies, [left, right]) => Ok(L::line([
                self.expression(*left, level::OR)?,
                self.alphabet.text(" ⇒ "),
                self.expression(*right, level::IMPLIES)?,
            ])),
            (Operator::Tuple, [arg]) => Ok(L::line([
                self.expression(*arg, level::IMPLIES)?,
                self.alphabet.text(","),
            ])
            .parens(self.alphabet)),
            (Operator::Tuple, _) => {
                Ok(self.list(args, ", ", level::IMPLIES)?.parens(self.alphabet))
            }
            _ if function == B::Magnitude.id() && args.len() == 1 => {
                Ok(self.expression(args[0], level::GUARD)?.fenced(
                    self.alphabet.choose(["│"; 4], ["|"; 4]),
                    self.alphabet.choose(["│"; 4], ["|"; 4]),
                ))
            }
            _ if function == B::Sqrt.id() && args.len() == 1 => Ok(L::radical(
                self.alphabet,
                self.expression(args[0], level::GUARD)?,
                "",
            )),
            _ if function == B::Piecewise.id() => self.piecewise(args),
            _ if args.is_empty() => self.one_line(e),
            _ => self.named(e, function, args),
        }
    }

    fn named(&mut self, e: Expr, function: FunctionId, args: &'w [Expr]) -> Result<L, Error> {
        let descriptor = crate::latex::name::descriptor(self.ctx, function)?;
        if descriptor.decorations.is_empty() {
            match (descriptor.name.as_str(), args) {
                ("vector_component", [value, index]) => {
                    if let NodeView::Integer(n) = self.ctx.view(*index)?
                        && !n.is_negative()
                    {
                        let text: String = n
                            .to_decimal()
                            .bytes()
                            .map(|digit| crate::names::subscript_digit(digit - b'0'))
                            .collect();
                        if matches!(self.alphabet, Alphabet::Unicode) {
                            return Ok(L::line([
                                self.expression(*value, level::ATOM)?,
                                self.alphabet.text(&text),
                            ]));
                        }
                    }
                    return self.one_line(e);
                }
                ("arctan_xy", [x, y]) => {
                    return Ok(L::line([
                        self.alphabet.text("arctan"),
                        L::line([
                            self.alphabet.text("x="),
                            self.expression(*x, level::IMPLIES)?,
                            self.alphabet.text(", y="),
                            self.expression(*y, level::IMPLIES)?,
                        ])
                        .parens(self.alphabet),
                    ]));
                }
                ("matrix_in_ring", [domain, body]) => {
                    return Ok(L::line([
                        self.expression(*body, level::ATOM)?,
                        self.alphabet.text(" over "),
                        self.expression(*domain, level::ATOM)?,
                    ]));
                }
                ("matrix", _) => {
                    if let Some(rows) = crate::structure::matrix_rows(self.ctx, args)? {
                        return self.matrix(rows);
                    }
                }
                ("symmetric_matrix", _) => {
                    if let Some(rows) = crate::structure::packed_matrix_rows(self.ctx, args)? {
                        return self.matrix(rows);
                    }
                }
                (op @ ("matrix_add" | "matrix_multiply"), [_, _]) => {
                    let separator = if op == "matrix_add" { " + " } else { "·" };
                    return Ok(self
                        .list(args, separator, level::POWER)?
                        .parens(self.alphabet));
                }
                ("matrix_power", [base, exponent]) => {
                    return Ok(L::power(
                        self.expression(*base, level::ATOM)?.parens(self.alphabet),
                        self.expression(*exponent, level::GUARD)?,
                    ));
                }
                ("PolynomialRing" | "Indeterminate" | "ring_element", _) => {
                    return self.one_line(e);
                }
                ("integral", [integrand, variable]) => {
                    return Ok(L::line([
                        self.alphabet.text("∫ "),
                        self.expression(*integrand, level::PRODUCT)?,
                        self.alphabet.text(" d"),
                        self.expression(*variable, level::ATOM)?,
                    ]));
                }
                ("limit", [body, variable, point] | [body, variable, point, _]) => {
                    let mut at = vec![
                        self.expression(*variable, level::ATOM)?,
                        self.alphabet.text(" → "),
                        self.expression(*point, level::PRODUCT)?,
                    ];
                    if let Some(&side) = args.get(3) {
                        if let Some(marker) = crate::structure::approach_side(self.ctx, side)? {
                            at.push(self.alphabet.text(marker));
                        } else {
                            return self.generic(function, args);
                        }
                    }
                    return Ok(L::line([
                        L::stack(vec![self.alphabet.text("lim"), L::line(at)], 0),
                        self.alphabet.text(" "),
                        self.expression(*body, level::PRODUCT)?,
                    ]));
                }
                (
                    "truncated_series" | "verin.internal.float" | "verin.internal.approximation",
                    _,
                ) => return self.one_line(e),
                _ => {}
            }
        }
        self.generic(function, args)
    }

    fn generic(&mut self, function: FunctionId, args: &[Expr]) -> Result<L, Error> {
        let mut text = String::new();
        crate::one_line::name::write_function(self.ctx, function, &mut text)?;
        Ok(L::line([
            self.alphabet.text(text),
            self.list(args, ", ", level::IMPLIES)?.parens(self.alphabet),
        ]))
    }

    fn piecewise(&mut self, args: &[Expr]) -> Result<L, Error> {
        let cells = args
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[value, condition]| {
                let value = self.expression(value, level::GUARD)?;
                let label = if crate::piecewise::is_otherwise(self.ctx, condition)? {
                    self.alphabet.text("otherwise")
                } else {
                    self.alphabet
                        .prefix("if ", self.expression(condition, level::IMPLIES)?)
                };
                Ok(vec![value, label])
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(L::grid(cells).left_brace(self.alphabet))
    }

    fn sum(&mut self, terms: &[Expr]) -> Result<L, Error> {
        let range = order_terms(self.ctx, terms, true, &mut self.scratch)?;
        let mut pieces = Vec::new();
        for index in range.clone() {
            let term = self.scratch.terms[index].1;
            if index == range.start {
                pieces.push(self.expression(term, level::PRODUCT)?);
            } else if is_negative_term(self.ctx, term, true)? {
                pieces.push(self.alphabet.text(" - "));
                pieces.push(match resolve(self.ctx, term, true)?.1 {
                    NodeView::Integer(n) => integer(n, true),
                    NodeView::Rational(q) => L::fraction(
                        self.alphabet,
                        integer(q.numerator(), true),
                        integer(q.denominator(), true),
                    ),
                    NodeView::Call { arguments: [], .. } => self.alphabet.text("∞"),
                    NodeView::Call { arguments, .. } => self.product(arguments, true)?,
                    _ => unreachable!("negative term"),
                });
            } else {
                pieces.push(self.alphabet.text(" + "));
                pieces.push(self.expression(term, level::PRODUCT)?);
            }
        }
        self.scratch.terms.truncate(range.start);
        Ok(L::line(pieces))
    }

    fn product(&mut self, factors: &[Expr], absolute: bool) -> Result<L, Error> {
        let p = split_product(self.ctx, factors, true, &mut self.scratch)?;
        let mut numerator = p
            .numerator_coefficient
            .into_iter()
            .map(|n| integer(n, true))
            .collect::<Vec<_>>();
        for index in p.numerator.clone() {
            if !numerator.is_empty() {
                numerator.push(self.alphabet.text("·"));
            }
            numerator.push(self.expression(self.scratch.factors[index], level::POWER)?);
        }
        if numerator.is_empty() {
            numerator.push(self.alphabet.text("1"));
        }
        let numerator = L::line(numerator);
        let result = if p.has_denominator() {
            let mut denominator = p
                .denominator_coefficient
                .into_iter()
                .map(|n| integer(n, true))
                .collect::<Vec<_>>();
            for index in p.denominator.clone() {
                if !denominator.is_empty() {
                    denominator.push(self.alphabet.text("·"));
                }
                let NodeView::Call {
                    arguments: [base, exponent],
                    ..
                } = resolve(self.ctx, self.scratch.factors[index], true)?.1
                else {
                    unreachable!("reciprocal power")
                };
                denominator.push(self.power(*base, *exponent, true)?);
            }
            L::fraction(self.alphabet, numerator, L::line(denominator))
        } else {
            numerator
        };
        self.scratch.factors.truncate(p.numerator.start);
        Ok(if p.negative && !absolute {
            self.alphabet.prefix("-", result)
        } else {
            result
        })
    }

    fn fold(&mut self, head: &str, index: L, range: Expr, body: L) -> Result<L, Error> {
        let operator = self.alphabet.text(match head {
            "sum" => "∑",
            "product" => "∏",
            _ => "∫",
        });
        let integral = head == "integral";
        let alphabet = self.alphabet;
        let join = |indices: L, relation, other| L::line([indices, alphabet.text(relation), other]);
        let (limits, differential) =
            if let Some([a, b]) = crate::bound::endpoint_pair(self.ctx, range)? {
                let (lo, hi) = (
                    self.expression(a, level::GUARD)?,
                    self.expression(b, level::GUARD)?,
                );
                let (lo, differential) = if integral {
                    (lo, Some(L::line([self.alphabet.text(" d"), index])))
                } else {
                    (join(index, " = ", lo), None)
                };
                (L::stack(vec![hi, operator, lo], 1), differential)
            } else {
                let range = self.expression(range, level::GUARD)?;
                (L::stack(vec![operator, join(index, " ∈ ", range)], 0), None)
            };
        Ok(L::line(
            [limits, self.alphabet.text(" "), body.parens(self.alphabet)]
                .into_iter()
                .chain(differential),
        ))
    }

    // Pad each row of a right-associated power tower once. Leave the
    // final power to the ordinary radical, reciprocal and i cases.
    fn tower(&mut self, base: Expr, mut exponent: Expr) -> Result<L, Error> {
        let mut bases = vec![self.power_base(base)?];
        while let NodeView::Call {
            function,
            arguments: [next, rest],
        } = self.ctx.view(exponent)?
            && function == B::Power.id()
            && matches!(self.ctx.view(*rest)?, NodeView::Call { function, .. } if function == B::Power.id())
        {
            self.scope.visit(self.ctx)?;
            bases.push(self.power_base(*next)?);
            exponent = *rest;
        }
        let top = self.expression(exponent, level::GUARD)?;
        Ok(L::tower(bases, top))
    }

    fn power(&mut self, base: Expr, exponent: Expr, absolute: bool) -> Result<L, Error> {
        let view = resolve(self.ctx, exponent, true)?.1;
        let exponent = match view {
            NodeView::Integer(n) if absolute => {
                if small(n) == Some(-1) {
                    return self.expression(base, level::POWER);
                }
                integer(n, true)
            }
            NodeView::Rational(q)
                if small(q.numerator()) == Some(if absolute { -1 } else { 1 }) =>
            {
                let mut index = String::new();
                if small(q.denominator()) != Some(2) {
                    write_integer(&mut index, q.denominator(), true);
                }
                return Ok(L::radical(
                    self.alphabet,
                    self.expression(base, level::GUARD)?,
                    &index,
                ));
            }
            NodeView::Rational(q) if absolute => L::fraction(
                self.alphabet,
                integer(q.numerator(), true),
                integer(q.denominator(), true),
            ),
            NodeView::Call { function, .. } if function == B::Power.id() => {
                return self.tower(base, exponent);
            }
            _ => self.expression(exponent, level::GUARD)?,
        };
        Ok(L::power(self.power_base(base)?, exponent))
    }

    fn power_base(&mut self, base: Expr) -> Result<L, Error> {
        let layout = self.expression(base, level::ATOM)?;
        // A fraction or a fold has parts below its baseline. Attach the
        // exponent to the whole value, not to its last line or bound.
        let (base, view) = resolve(self.ctx, base, true)?;
        let needs_group = match view {
            NodeView::Rational(q) => !is_negative(q.numerator()),
            NodeView::Call { function, .. } => {
                let scoped = verin_rewriting::binder::names(self.ctx, base)?.map(|(bare, _)| bare);
                let function = match scoped.map(|bare| self.ctx.view(bare)).transpose()? {
                    Some(NodeView::Call { function, .. }) => function,
                    _ => function,
                };
                self.ctx
                    .registry()
                    .function_descriptor(function)
                    .is_some_and(|d| {
                        matches!(d.name.as_str(), "sum" | "product" | "integral" | "limit")
                    })
            }
            _ => false,
        };
        Ok(if needs_group {
            layout.parens(self.alphabet)
        } else {
            layout
        })
    }
}
