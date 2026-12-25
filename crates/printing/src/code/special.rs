//! Spell public Python keywords instead of the internal head's positional slots.

use verin_kernel::{BuiltinFunction, Error, Expr, NodeView};

use super::{Printer, level};

#[path = "generated/special_keywords.rs"]
mod generated;

impl Printer<'_, '_> {
    pub(super) fn special(&mut self, name: &str, arguments: &[Expr]) -> Result<bool, Error> {
        match (name, arguments) {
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
            ("jacobi_sn" | "jacobi_cn" | "jacobi_dn" | "jacobi_amplitude", &[z, m]) => {
                self.start_special(name, z)?;
                self.keyword("parameter", m)?;
            }
            _ => {
                let Some(keywords) = generated::keywords(name) else {
                    return Ok(false);
                };
                if arguments.len() > keywords.len() {
                    return Ok(false);
                }
                self.out.push_str("special.");
                self.out.push_str(name);
                self.out.push('(');
                for (index, (&argument, keyword)) in arguments.iter().zip(keywords).enumerate() {
                    if index != 0 {
                        self.out.push_str(", ");
                    }
                    if let Some(keyword) = keyword {
                        self.out.push_str(keyword);
                        self.out.push('=');
                    }
                    self.expression(argument, level::OR)?;
                }
            }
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
