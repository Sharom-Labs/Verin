//! The real fragment shared by Cedar expressions and OSR's interpretation.
//! Every partial operation adds its domain predicate; no junk value becomes
//! a valid solution by using Lean's total functions at a pole.

use cedar_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdMap, NodeView, StandardDomain};

use super::super::{statement::push, terms::unsupported};

pub(super) struct Real<'c, 'w> {
    pub(super) ctx: &'c Ctx<'w>,
    pub(super) variable: Expr,
    names: IdMap<Expr, String>,
    pub(super) parameters: Vec<Expr>,
}

impl<'c, 'w> Real<'c, 'w> {
    pub(super) fn new(ctx: &'c Ctx<'w>, variable: Expr) -> Result<Self, Error> {
        if !matches!(ctx.view(variable)?, NodeView::Symbol(_)) || !is_real(ctx, variable)? {
            return Err(unsupported("Rubi replay needs a declared real variable"));
        }
        Ok(Self {
            ctx,
            variable,
            names: IdMap::default(),
            parameters: Vec::new(),
        })
    }

    pub(super) fn value(
        &mut self,
        e: Expr,
        x: &str,
        domain: &mut Vec<String>,
    ) -> Result<String, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => format!("({n} : ℝ)"),
            NodeView::Rational(q) => format!("(({} : ℝ) / {})", q.numerator(), q.denominator()),
            NodeView::Symbol(_) if e == self.variable && !x.is_empty() => x.into(),
            NodeView::Symbol(_) if e != self.variable && is_real(self.ctx, e)? => {
                if let Some(name) = self.names.get(&e) {
                    name.clone()
                } else {
                    let name = format!("cedar_param{}", self.parameters.len());
                    self.parameters.push(e);
                    self.names.insert(e, name.clone());
                    name
                }
            }
            NodeView::Guarded { value, conditions } => {
                for &guard in conditions {
                    let guard = self.condition(guard, x)?;
                    push(domain, guard);
                }
                self.value(value, x, domain)?
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                let is = |b: B| b.id() == function;
                let name = self
                    .ctx
                    .registry()
                    .function_descriptor(function)
                    .map_or("", |d| d.name.as_str());
                match arguments {
                    args if is(B::Add) || is(B::Multiply) => {
                        let op = if is(B::Add) { " + " } else { " * " };
                        let terms = args
                            .iter()
                            .map(|&arg| self.value(arg, x, domain))
                            .collect::<Result<Vec<_>, _>>()?;
                        format!("({})", terms.join(op))
                    }
                    &[base, power] if is(B::Power) => {
                        let base = self.value(base, x, domain)?;
                        match self.ctx.view(power)? {
                            NodeView::Integer(n) if !n.is_negative() => {
                                format!("({base} ^ ({n} : ℕ))")
                            }
                            NodeView::Integer(n) => {
                                push(domain, format!("{base} ≠ 0"));
                                format!("({base} ^ ({n} : ℤ))")
                            }
                            NodeView::Rational(q)
                                if q.numerator().to_i64() == Some(1)
                                    && q.denominator().to_i64() == Some(2) =>
                            {
                                push(domain, format!("0 ≤ {base}"));
                                format!("(Real.sqrt {base})")
                            }
                            _ => {
                                return Err(unsupported(
                                    "a noninteger or symbolic exponent in real Rubi replay",
                                ));
                            }
                        }
                    }
                    [] if name == "pi" => "Real.pi".into(),
                    &[arg] => {
                        let a = self.value(arg, x, domain)?;
                        let lean = match name {
                            "exp" => "Real.exp",
                            "log" => {
                                // A principal log is a real value only on the positive ray.
                                push(domain, format!("0 < {a}"));
                                "Real.log"
                            }
                            "sin" => "Real.sin",
                            "cos" => "Real.cos",
                            "tan" => {
                                push(domain, format!("Real.cos {a} ≠ 0"));
                                "Real.tan"
                            }
                            "arctan" => "Real.arctan",
                            "sinh" => "Real.sinh",
                            "cosh" => "Real.cosh",
                            "tanh" => "Real.tanh",
                            "arcsin" | "arccos" => {
                                push(domain, format!("-1 ≤ {a} ∧ {a} ≤ 1"));
                                if name == "arcsin" {
                                    "Real.arcsin"
                                } else {
                                    "Real.arccos"
                                }
                            }
                            "sqrt" => {
                                push(domain, format!("0 ≤ {a}"));
                                "Real.sqrt"
                            }
                            _ if is(B::Magnitude) => return Ok(format!("|{a}|")),
                            _ => {
                                return Err(unsupported(format!(
                                    "the real Rubi function '{name}'"
                                )));
                            }
                        };
                        format!("({lean} {a})")
                    }
                    _ => return Err(unsupported(format!("the real Rubi call '{name}'"))),
                }
            }
            _ => {
                return Err(unsupported(
                    "an unsupported real Rubi term (possibly a held integral or case split)",
                ));
            }
        })
    }

    fn condition(&mut self, e: Expr, x: &str) -> Result<String, Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(e)?
        else {
            return Err(unsupported("a nonrelational Rubi guard"));
        };
        let is = |b: B| b.id() == function;
        if is(B::True) || is(B::False) {
            return Ok(if is(B::True) { "True" } else { "False" }.into());
        }
        if let &[p] = arguments
            && is(B::Not)
        {
            return Ok(format!("¬ ({})", self.condition(p, x)?));
        }
        if is(B::And) || is(B::Or) {
            let op = if is(B::And) { " ∧ " } else { " ∨ " };
            let conditions = arguments
                .iter()
                .map(|&p| self.condition(p, x))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(format!("({})", conditions.join(op)));
        }
        let &[a, b] = arguments else {
            return Err(unsupported("an unexpected Rubi guard"));
        };
        let op = [
            (B::Equal, "="),
            (B::NotEqual, "≠"),
            (B::Less, "<"),
            (B::LessOrEqual, "≤"),
            (B::Greater, ">"),
            (B::GreaterOrEqual, "≥"),
        ]
        .into_iter()
        .find_map(|(k, op)| is(k).then_some(op))
        .ok_or_else(|| unsupported("a Rubi guard outside the real relations"))?;
        let mut domain = Vec::new();
        let left = self.value(a, x, &mut domain)?;
        let right = self.value(b, x, &mut domain)?;
        push(&mut domain, format!("({left} {op} {right})"));
        Ok(super::super::statement::conjunction(&domain))
    }
}

fn is_real(ctx: &Ctx<'_>, e: Expr) -> Result<bool, Error> {
    Ok(ctx
        .stored_facts(e)?
        .domain
        .standard
        .contains(StandardDomain::REALS)
        && crate::scalars::finite_symbol(ctx, e)?)
}
