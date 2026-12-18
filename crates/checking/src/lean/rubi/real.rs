//! The real fragment shared by Cedar expressions and OSR's interpretation.
//! Every partial operation adds its domain predicate; no junk value becomes
//! a valid solution by using Lean's total functions at a pole.

use cedar_kernel::{
    BuiltinFunction as B, Ctx, Error, Expr, FactBits, IdMap, NodeView, StandardDomain,
};

use super::super::{statement::push, terms::unsupported};

#[derive(Default)]
pub(super) struct Domain {
    pub(super) explicit: Vec<String>,
    pub(super) real_only: Vec<String>,
}

impl Domain {
    pub(super) fn all(&self) -> Vec<String> {
        let mut all = self.explicit.clone();
        for fact in &self.real_only {
            push(&mut all, fact.clone());
        }
        all
    }
}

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

    pub(super) fn value(&mut self, e: Expr, x: &str, domain: &mut Domain) -> Result<String, Error> {
        Ok(match self.ctx.view(e)? {
            NodeView::Integer(n) => format!("({n} : ℝ)"),
            NodeView::Rational(q) => format!("(({} : ℝ) / {})", q.numerator(), q.denominator()),
            NodeView::Symbol(_) if e == self.variable && !x.is_empty() => {
                if let Some(fact) = self.sign(e, x)? {
                    push(&mut domain.explicit, fact);
                }
                x.into()
            }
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
                    let guard = self.condition(guard, x, domain)?;
                    push(&mut domain.explicit, guard);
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
                    args if is(B::Piecewise) => {
                        return super::pieces::render(self, args, x, domain);
                    }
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
                                push(&mut domain.explicit, format!("{base} ≠ (0 : ℝ)"));
                                format!("({base} ^ ({n} : ℤ))")
                            }
                            NodeView::Rational(q)
                                if q.numerator().to_i64() == Some(1)
                                    && q.denominator().to_i64() == Some(2) =>
                            {
                                push(&mut domain.real_only, format!("(0 : ℝ) ≤ {base}"));
                                format!("(Real.sqrt {base})")
                            }
                            _ => {
                                let power = self.value(power, "", domain)?;
                                push(&mut domain.real_only, format!("(0 : ℝ) < {base}"));
                                format!("({base} ^ {power})")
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
                                if let NodeView::Call {
                                    function,
                                    arguments: &[u],
                                } = self.ctx.view(arg)?
                                    && function == B::Magnitude.id()
                                {
                                    let u = self.value(u, x, domain)?;
                                    push(&mut domain.explicit, format!("{u} ≠ (0 : ℝ)"));
                                } else {
                                    push(&mut domain.explicit, format!("{a} ≠ (0 : ℝ)"));
                                    push(&mut domain.real_only, format!("(0 : ℝ) < {a}"));
                                }
                                "Real.log"
                            }
                            "sin" => "Real.sin",
                            "cos" => "Real.cos",
                            "tan" => {
                                push(&mut domain.explicit, format!("Real.cos {a} ≠ 0"));
                                "Real.tan"
                            }
                            "arctan" => "Real.arctan",
                            "arsinh" => "Real.arsinh",
                            "arcosh" => {
                                push(&mut domain.real_only, format!("(1 : ℝ) ≤ {a}"));
                                "Real.arcosh"
                            }
                            "artanh" => {
                                push(&mut domain.real_only, format!("(-1 : ℝ) < {a}"));
                                push(&mut domain.real_only, format!("{a} < (1 : ℝ)"));
                                "Real.artanh"
                            }
                            "sinh" => "Real.sinh",
                            "cosh" => "Real.cosh",
                            "tanh" => "Real.tanh",
                            "arcsin" | "arccos" => {
                                push(&mut domain.real_only, format!("(-1 : ℝ) ≤ {a}"));
                                push(&mut domain.real_only, format!("{a} ≤ (1 : ℝ)"));
                                if name == "arcsin" {
                                    "Real.arcsin"
                                } else {
                                    "Real.arccos"
                                }
                            }
                            "sqrt" => {
                                push(&mut domain.real_only, format!("(0 : ℝ) ≤ {a}"));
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

    pub(super) fn sign(&self, e: Expr, name: &str) -> Result<Option<String>, Error> {
        let facts = self.ctx.stored_facts(e)?.bits;
        Ok([
            (FactBits::POSITIVE, format!("(0 : ℝ) < {name}")),
            (FactBits::NEGATIVE, format!("{name} < (0 : ℝ)")),
            (FactBits::ZERO, format!("{name} = (0 : ℝ)")),
            (FactBits::NONZERO, format!("{name} ≠ (0 : ℝ)")),
            (FactBits::NONNEGATIVE, format!("(0 : ℝ) ≤ {name}")),
            (FactBits::NONPOSITIVE, format!("{name} ≤ (0 : ℝ)")),
        ]
        .into_iter()
        .find_map(|(bit, p)| facts.contains(bit).then_some(p)))
    }

    pub(super) fn condition(
        &mut self,
        e: Expr,
        x: &str,
        domain: &mut Domain,
    ) -> Result<String, Error> {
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
        if is(B::And) {
            let conditions = arguments
                .iter()
                .map(|&p| self.condition(p, x, domain))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(super::super::statement::conjunction(&conditions));
        }
        let &[a, b] = arguments else {
            return Err(unsupported("an unexpected Rubi guard"));
        };
        let (op, a, b) = match [
            B::Equal,
            B::NotEqual,
            B::Less,
            B::LessOrEqual,
            B::Greater,
            B::GreaterOrEqual,
        ]
        .into_iter()
        .find(|&b| is(b))
        {
            Some(B::Equal) => ("=", a, b),
            Some(B::NotEqual) => ("≠", a, b),
            Some(B::Less) => ("<", a, b),
            Some(B::LessOrEqual) => ("≤", a, b),
            Some(B::Greater) => ("<", b, a),
            Some(B::GreaterOrEqual) => ("≤", b, a),
            _ => return Err(unsupported("a Rubi guard outside the real relations")),
        };
        let left = self.value(a, x, domain)?;
        let right = self.value(b, x, domain)?;
        Ok(format!("{left} {op} {right}"))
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
