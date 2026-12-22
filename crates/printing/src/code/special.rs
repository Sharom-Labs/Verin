//! Spell public Python keywords instead of the internal head's positional slots.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use super::{Printer, level};

impl Printer<'_, '_> {
    pub(super) fn special(&mut self, name: &str, arguments: &[Expr]) -> Result<bool, Error> {
        match (name, arguments) {
            ("gamma_function" | "log_gamma" | "zeta_function", &[z]) => {
                self.start_special(name, z)?;
            }
            ("polylog" | "polygamma", &[z, order]) => {
                self.start_special(name, z)?;
                self.keyword("order", order)?;
            }
            ("zeta_function", &[s, a]) => {
                self.start_special(name, s)?;
                self.keyword("a", a)?;
            }
            ("hypergeometric", &[z, upper, lower]) => {
                self.start_special(name, z)?;
                self.parameter_list("upper", upper, false)?;
                self.parameter_list("lower", lower, false)?;
            }
            ("appell_f1", &[x, y, a, bs, c]) => {
                self.start_special(name, x)?;
                self.out.push_str(", ");
                self.expression(y, level::OR)?;
                self.keyword("upper", a)?;
                self.parameter_list("upper_per_variable", bs, true)?;
                self.keyword("lower", c)?;
            }
            _ => return Ok(false),
        }
        self.out.push(')');
        Ok(true)
    }

    fn start_special(&mut self, name: &str, operand: Expr) -> Result<(), Error> {
        self.out.push_str("special.");
        self.out.push_str(name);
        self.out.push('(');
        self.expression(operand, level::OR)
    }

    fn keyword(&mut self, key: &str, value: Expr) -> Result<(), Error> {
        self.keyword_name(key);
        self.expression(value, level::OR)
    }

    fn keyword_name(&mut self, key: &str) {
        self.out.push_str(", ");
        self.out.push_str(key);
        self.out.push('=');
    }

    fn parameter_list(&mut self, key: &str, value: Expr, pair: bool) -> Result<(), Error> {
        let NodeView::Call {
            function,
            arguments,
        } = self.ctx.view(value)?
        else {
            unreachable!("hypergeometric parameter groups are tuples")
        };
        debug_assert_eq!(function, BuiltinFunction::Tuple.id());
        self.keyword_name(key);
        self.out.push(if pair { '(' } else { '[' });
        self.joined(arguments, ", ", level::OR)?;
        self.out.push(if pair { ')' } else { ']' });
        Ok(())
    }
}
