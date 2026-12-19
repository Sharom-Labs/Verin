//! Two-dimensional expression rendering. The layout never reparses text:
//! signs, grouping, binders and entries come from the same tree as `str`.

mod layout;

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, FunctionId, Integer, NodeView};

use crate::numbers::{is_negative, small, write_integer};
use crate::operators::{Operator, Relation, classify, level};
use crate::structure::{
    Scratch, is_negative_term, is_reciprocal, number_sign, order_terms, resolve, split_product,
};

use layout::Layout as L;

pub(crate) fn write(ctx: &Ctx<'_>, e: Expr, out: &mut String) -> Result<(), Error> {
    Printer {
        ctx,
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

fn prefix(text: &str, value: L) -> L {
    L::line([L::text(text), value])
}

impl<'w> Printer<'_, 'w> {
    fn expression(&mut self, e: Expr, required: u8) -> Result<L, Error> {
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
                let fraction =
                    L::fraction(integer(q.numerator(), true), integer(q.denominator(), true));
                if is_negative(q.numerator()) {
                    prefix("-", fraction)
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
                    L::text(text)
                } else {
                    self.expression(head, level::ATOM)?
                };
                L::line([head, self.list(arguments, ", ", level::IMPLIES)?.parens()])
            }
            NodeView::Guarded { value, conditions } => L::line([
                self.expression(value, level::IMPLIES)?,
                L::text("  "),
                self.list(conditions, ", ", level::IMPLIES)?.parens(),
            ]),
            NodeView::Slot(index) if (index as usize) < self.slots.len() => {
                L::text(self.slots[self.slots.len() - 1 - index as usize].clone())
            }
            NodeView::Lambda { arity, body } => {
                let names = self.scope.fresh(self.ctx, arity, &self.slots)?;
                let head = names.join(", ");
                let depth = self.slots.len();
                self.slots.extend(names.into_iter().rev());
                let body = self.expression(body, level::IMPLIES)?;
                self.slots.truncate(depth);
                L::line([
                    L::text(if arity == 1 {
                        head
                    } else {
                        format!("({head})")
                    }),
                    L::text(" ↦ "),
                    body,
                ])
                .parens()
            }
            NodeView::Operator {
                name: None,
                formula,
            } => prefix(
                "Operator",
                self.expression(formula, level::IMPLIES)?.parens(),
            ),
            _ => self.one_line(e)?,
        };
        Ok(if binding < required {
            layout.parens()
        } else {
            layout
        })
    }

    fn one_line(&self, e: Expr) -> Result<L, Error> {
        let mut text = String::new();
        crate::one_line::write_with_scope(self.ctx, e, &mut text, &self.scope, &self.slots, false)?;
        Ok(L::text(text))
    }

    fn list(&mut self, args: &[Expr], separator: &str, required: u8) -> Result<L, Error> {
        let mut pieces = Vec::new();
        for (i, &arg) in args.iter().enumerate() {
            if i > 0 {
                pieces.push(L::text(separator));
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
                let operator = match head {
                    "sum" => "∑",
                    "product" => "∏",
                    _ => "∫",
                };
                let bounds = L::line([
                    self.expression(indices, level::GUARD)?,
                    L::text(" ∈ "),
                    self.expression(over, level::GUARD)?,
                ]);
                return Ok(L::line([
                    L::stack(vec![L::text(operator), bounds], 0),
                    L::text(" "),
                    self.expression(body, level::GUARD)?.parens(),
                ]));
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
            && (self.ctx.registry().function("sum") == Some(function)
                || self.ctx.registry().function("product") == Some(function))
            && let NodeView::Lambda { arity: 1, body } = self.ctx.view(*lambda)?
        {
            let name = if self.ctx.registry().function("sum") == Some(function) {
                "∑"
            } else {
                "∏"
            };
            let names = self.scope.fresh(self.ctx, 1, &self.slots)?;
            let bounds = L::line([
                L::text(format!("{} ∈ ", names[0])),
                self.expression(*over, level::GUARD)?,
            ]);
            self.slots.extend(names);
            let body = self.expression(body, level::GUARD)?;
            self.slots.pop();
            return Ok(L::line([
                L::stack(vec![L::text(name), bounds], 0),
                L::text(" "),
                body.parens(),
            ]));
        }
        match (classify(function), args) {
            (Operator::Add, _) => self.sum(args),
            (Operator::Multiply, _) => self.product(args, false),
            (Operator::Power, [base, exponent]) => {
                if crate::one_line::is_imaginary_unit(self.ctx, args)? {
                    Ok(L::text("ⅈ"))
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
            (Operator::Not, [arg]) => Ok(prefix("¬", self.expression(*arg, level::ATOM)?)),
            (Operator::Implies, [left, right]) => Ok(L::line([
                self.expression(*left, level::OR)?,
                L::text(" ⇒ "),
                self.expression(*right, level::IMPLIES)?,
            ])),
            (Operator::Tuple, [arg]) => {
                Ok(L::line([self.expression(*arg, level::IMPLIES)?, L::text(",")]).parens())
            }
            (Operator::Tuple, _) => Ok(self.list(args, ", ", level::IMPLIES)?.parens()),
            _ if function == B::Magnitude.id() && args.len() == 1 => Ok(self
                .expression(args[0], level::GUARD)?
                .fenced(["│"; 4], ["│"; 4])),
            _ if function == B::Sqrt.id() && args.len() == 1 => {
                Ok(L::radical(self.expression(args[0], level::GUARD)?, ""))
            }
            _ if function == B::Piecewise.id() => self.piecewise(args),
            _ if args.is_empty() => self.one_line(e),
            _ => self.named(e, function, args),
        }
    }

    fn named(&mut self, e: Expr, function: FunctionId, args: &'w [Expr]) -> Result<L, Error> {
        let descriptor = crate::latex::name::descriptor(self.ctx, function)?;
        if descriptor.decorations.is_empty() {
            match (descriptor.name.as_str(), args) {
                ("arctan_xy", [x, y]) => {
                    return Ok(L::line([
                        L::text("arctan"),
                        L::line([
                            L::text("x="),
                            self.expression(*x, level::IMPLIES)?,
                            L::text(", y="),
                            self.expression(*y, level::IMPLIES)?,
                        ])
                        .parens(),
                    ]));
                }
                ("matrix_in_ring", [domain, body]) => {
                    return Ok(L::line([
                        self.expression(*body, level::ATOM)?,
                        L::text(" over "),
                        self.expression(*domain, level::ATOM)?,
                    ]));
                }
                ("matrix", _) => {
                    if let Some(rows) = crate::structure::matrix_rows(self.ctx, args)? {
                        let cells = rows
                            .into_iter()
                            .map(|row| {
                                row.iter()
                                    .map(|&cell| self.expression(cell, level::GUARD))
                                    .collect()
                            })
                            .collect::<Result<_, Error>>()?;
                        return Ok(
                            L::grid(cells).fenced(["[", "⎡", "⎢", "⎣"], ["]", "⎤", "⎥", "⎦"])
                        );
                    }
                }
                (op @ ("matrix_add" | "matrix_multiply"), [_, _]) => {
                    let separator = if op == "matrix_add" { " + " } else { "·" };
                    return Ok(self.list(args, separator, level::POWER)?.parens());
                }
                ("matrix_power", [base, exponent]) => {
                    return Ok(L::power(
                        self.expression(*base, level::ATOM)?.parens(),
                        self.expression(*exponent, level::GUARD)?,
                    ));
                }
                ("PolynomialRing" | "Indeterminate" | "ring_element", _) => {
                    return self.one_line(e);
                }
                ("integral", [integrand, variable]) => {
                    return Ok(L::line([
                        L::text("∫ "),
                        self.expression(*integrand, level::PRODUCT)?,
                        L::text(" d"),
                        self.expression(*variable, level::ATOM)?,
                    ]));
                }
                ("limit", [body, variable, point] | [body, variable, point, _]) => {
                    let mut at = vec![
                        self.expression(*variable, level::ATOM)?,
                        L::text(" → "),
                        self.expression(*point, level::PRODUCT)?,
                    ];
                    if let Some(&side) = args.get(3) {
                        if let Some(marker) = crate::structure::approach_side(self.ctx, side)? {
                            at.push(L::text(marker));
                        } else {
                            return self.generic(function, args);
                        }
                    }
                    return Ok(L::line([
                        L::stack(vec![L::text("lim"), L::line(at)], 0),
                        L::text(" "),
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
            L::text(text),
            self.list(args, ", ", level::IMPLIES)?.parens(),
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
                    L::text("otherwise")
                } else {
                    prefix("if ", self.expression(condition, level::IMPLIES)?)
                };
                Ok(vec![value, label])
            })
            .collect::<Result<Vec<_>, Error>>()?;
        Ok(L::grid(cells).left_brace())
    }

    fn sum(&mut self, terms: &[Expr]) -> Result<L, Error> {
        let range = order_terms(self.ctx, terms, true, &mut self.scratch)?;
        let mut pieces = Vec::new();
        for index in range.clone() {
            let term = self.scratch.terms[index].1;
            if index == range.start {
                pieces.push(self.expression(term, level::PRODUCT)?);
            } else if is_negative_term(self.ctx, term, true)? {
                pieces.push(L::text(" - "));
                pieces.push(match resolve(self.ctx, term, true)?.1 {
                    NodeView::Integer(n) => integer(n, true),
                    NodeView::Rational(q) => {
                        L::fraction(integer(q.numerator(), true), integer(q.denominator(), true))
                    }
                    NodeView::Call { arguments: [], .. } => L::text("∞"),
                    NodeView::Call { arguments, .. } => self.product(arguments, true)?,
                    _ => unreachable!("negative term"),
                });
            } else {
                pieces.push(L::text(" + "));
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
                numerator.push(L::text("·"));
            }
            numerator.push(self.expression(self.scratch.factors[index], level::POWER)?);
        }
        if numerator.is_empty() {
            numerator.push(L::text("1"));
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
                    denominator.push(L::text("·"));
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
            L::fraction(numerator, L::line(denominator))
        } else {
            numerator
        };
        self.scratch.factors.truncate(p.numerator.start);
        Ok(if p.negative && !absolute {
            prefix("-", result)
        } else {
            result
        })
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
                return Ok(L::radical(self.expression(base, level::GUARD)?, &index));
            }
            NodeView::Rational(q) if absolute => {
                L::fraction(integer(q.numerator(), true), integer(q.denominator(), true))
            }
            _ => self.expression(exponent, level::GUARD)?,
        };
        Ok(L::power(self.expression(base, level::ATOM)?, exponent))
    }
}
