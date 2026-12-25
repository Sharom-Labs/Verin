//! Applied notation for the heads whose arguments make up a mathematical
//! layout, rather than a call to a named operator.

use verin_kernel::{BuiltinFunction as B, Error, Expr, NodeView};

use super::{Printer, level};
use crate::structure::{approach_side, resolve};

impl<'w> Printer<'_, 'w> {
    /// Group binders or infix notation when used as a tighter operand.
    pub(super) fn grouped(
        &mut self,
        required: u8,
        render: impl FnOnce(&mut Self) -> Result<(), Error>,
    ) -> Result<(), Error> {
        if required > level::SUM {
            self.out.push_str(r"\left(");
        }
        render(self)?;
        if required > level::SUM {
            self.out.push_str(r"\right)");
        }
        Ok(())
    }

    pub(super) fn fold_bounds(
        &mut self,
        head: &str,
        range: Expr,
        index: impl FnOnce(&mut Self) -> Result<(), Error>,
    ) -> Result<(), Error> {
        self.out.push_str(match head {
            "sum" => r"\sum_{",
            "product" => r"\prod_{",
            _ => r"\int_{",
        });
        if let Some([lo, hi]) = crate::bound::endpoint_pair(self.ctx, range)? {
            if head != "integral" {
                index(self)?;
                self.out.push('=');
            }
            self.expression(lo, level::GUARD)?;
            self.out.push_str("}^{");
            self.expression(hi, level::GUARD)?;
        } else {
            index(self)?;
            self.out.push_str(r"\,\in\,");
            self.expression(range, level::GUARD)?;
        }
        self.out.push('}');
        Ok(())
    }

    pub(super) fn series(&mut self, parts: crate::one_line::series::Parts) -> Result<(), Error> {
        for (index, &term) in parts.terms.iter().enumerate() {
            if index == 0 {
                self.expression(term, level::SUM)?;
            } else if crate::structure::is_negative_term(self.ctx, term, true)? {
                self.out.push_str(" - ");
                let minus_one = self.ctx.integer(verin_kernel::Integer::from_i64(-1))?;
                self.expression(self.ctx.multiply(minus_one, term)?, level::PRODUCT)?;
            } else {
                self.out.push_str(" + ");
                self.expression(term, level::PRODUCT)?;
            }
        }
        if !parts.terms.is_empty() {
            self.out.push_str(" + ");
        }
        self.out.push_str(r"O\left(");
        self.expression(parts.remainder, level::SUM)?;
        if let Some((point, mark)) = parts.approach {
            self.out.push_str(", ");
            self.expression(parts.variable, level::SUM)?;
            self.out.push_str(r" \to ");
            self.expression(point, level::SUM)?;
            match mark {
                "⁺" => self.out.push_str("^{+}"),
                "⁻" => self.out.push_str("^{-}"),
                _ => {}
            }
        }
        self.out.push_str(r"\right)");
        Ok(())
    }

    pub(super) fn matrix_script(
        &mut self,
        base: Expr,
        script: Option<Expr>,
        suffix: &str,
    ) -> Result<(), Error> {
        // A visible group keeps e.g. (A^T)^2 different from A^(T^2).
        self.out.push_str(r"\left(");
        self.expression(base, level::GUARD)?;
        self.out.push_str(r"\right)^{");
        if let Some(script) = script {
            self.expression(script, level::GUARD)?;
        } else {
            self.out.push_str(suffix);
        }
        self.out.push('}');
        Ok(())
    }

    #[cold]
    pub(super) fn interval(&mut self, args: [Expr; 4]) -> Result<(), Error> {
        let [start, end, left, right] = args;
        let is_open = |flag| {
            Ok::<_, Error>(
                matches!(resolve(self.ctx, flag, true)?.1, NodeView::Call { function, arguments: [] } if function == B::True.id()),
            )
        };
        self.out
            .push_str(if is_open(left)? { r"\left(" } else { r"\left[" });
        self.expression(start, level::IMPLIES)?;
        self.out.push_str(", ");
        self.expression(end, level::IMPLIES)?;
        self.out.push_str(if is_open(right)? {
            r"\right)"
        } else {
            r"\right]"
        });
        Ok(())
    }

    #[cold]
    pub(super) fn rectangle(&mut self, real: Expr, imaginary: Expr) -> Result<(), Error> {
        self.out.push_str(r"\left(");
        self.expression(real, level::ATOM)?;
        self.out.push_str(r" + i\,");
        self.expression(imaginary, level::ATOM)?;
        self.out.push_str(r"\right)");
        Ok(())
    }

    #[cold]
    pub(super) fn finite_set(&mut self, args: &[Expr]) -> Result<(), Error> {
        if args.is_empty() {
            self.out.push_str(r"\varnothing");
        } else {
            self.out.push_str(r"\left\{");
            self.joined(args, ", ", level::IMPLIES)?;
            self.out.push_str(r"\right\}");
        }
        Ok(())
    }

    #[cold]
    pub(super) fn image_set(&mut self, element: Expr, variables: &[Expr]) -> Result<(), Error> {
        let (variables, restriction) = match variables.split_last() {
            Some((&last, variables)) if !matches!(self.ctx.view(last)?, NodeView::Symbol(_)) => {
                (variables, Some(last))
            }
            _ => (variables, None),
        };
        if !variables
            .iter()
            .all(|&v| matches!(self.ctx.view(v), Ok(NodeView::Symbol(_))))
        {
            self.out.push_str(r"\operatorname{ImageSet}");
            self.out.push_str(r"\left(");
            self.expression(element, level::IMPLIES)?;
            if !variables.is_empty() {
                self.out.push_str(", ");
            }
            self.joined(variables, ", ", level::IMPLIES)?;
            self.out.push_str(r"\right)");
            return Ok(());
        }
        self.out.push_str(r"\left\{");
        self.expression(element, level::IMPLIES)?;
        if !variables.is_empty() {
            self.out.push_str(r" \;\middle|\; ");
        }
        for (i, &variable) in variables.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.expression(variable, level::ATOM)?;
            if let NodeView::Symbol(id) = self.ctx.view(variable)? {
                let domain = self.ctx.symbol_definition(id)?.domain;
                self.out.push_str(r" \in ");
                if let Some(domain) = domain {
                    self.expression(domain, level::IMPLIES)?;
                } else {
                    self.out.push_str(r"\mathbb{C}");
                }
            }
        }
        if let Some(condition) = restriction {
            self.out.push_str(r",\quad ");
            self.expression(condition, level::IMPLIES)?;
        }
        self.out.push_str(r"\right\}");
        Ok(())
    }

    #[cold]
    pub(super) fn integral(&mut self, integrand: Expr, variable: Expr) -> Result<(), Error> {
        self.out.push_str(r"\int ");
        self.expression(integrand, level::PRODUCT)?;
        self.out.push_str(r"\,\mathrm{d}");
        self.expression(variable, level::ATOM)
    }

    #[cold]
    pub(super) fn limit(&mut self, args: &[Expr]) -> Result<(), Error> {
        let [body, variable, point, ..] = args else {
            unreachable!("limit arguments")
        };
        let side = match args.get(3) {
            Some(&side) => match approach_side(self.ctx, side)? {
                Some("⁺") => "^{+}",
                Some("⁻") => "^{-}",
                _ => {
                    self.out.push_str(r"\operatorname{limit}");
                    return self.arguments(args);
                }
            },
            None => "",
        };
        self.out.push_str(r"\lim_{");
        self.expression(*variable, level::ATOM)?;
        self.out.push_str(r"\to ");
        self.expression(
            *point,
            if side.is_empty() {
                level::PRODUCT
            } else {
                level::ATOM
            },
        )?;
        self.out.push_str(side);
        self.out.push_str("} ");
        self.expression(*body, level::PRODUCT)
    }
}
