//! Elliptic notation never guesses whether a bare number is a parameter or modulus.

use verin_kernel::{Error, Expr, Value};

use super::{Kind, Parser};

impl Parser<'_, '_, '_> {
    pub(super) fn elliptic_arguments(&mut self, name: &str, start: usize) -> Result<Expr, Error> {
        let third = name == "elliptic_integral_third_kind";
        let keyword = |parser: &Self| {
            matches!(parser.peek().kind, Kind::Name { .. })
                && parser
                    .tokens
                    .get(parser.position + 1)
                    .is_some_and(|t| t.kind == Kind::Equal)
        };
        let wrong = |parser: &Self| {
            parser.source.error(start, parser.peek().end, if third {
                "supply characteristic=n and either parameter=m or modulus=k, after an optional amplitude"
            } else {
                "supply parameter=m or modulus=k, after an optional amplitude"
            })
        };
        let phi = if keyword(self) {
            Value::Nothing
        } else {
            if self.peek().kind == Kind::Close {
                return Err(wrong(self));
            }
            let phi = self.item()?;
            if self.peek().kind != Kind::Comma {
                return Err(wrong(self));
            }
            self.advance();
            Value::Expr(phi)
        };
        let mut characteristic = Value::Nothing;
        let mut parameter = Value::Nothing;
        let mut modulus = Value::Nothing;
        loop {
            if !keyword(self) {
                return Err(wrong(self));
            }
            let Kind::Name {
                name: option,
                decorations,
            } = self.take().kind
            else {
                unreachable!("keyword lookahead requires a name")
            };
            let slot = match option.as_str() {
                "characteristic" if third => &mut characteristic,
                "parameter" => &mut parameter,
                "modulus" => &mut modulus,
                _ => return Err(wrong(self)),
            };
            if !decorations.is_empty() || *slot != Value::Nothing {
                return Err(wrong(self));
            }
            self.advance();
            *slot = Value::Expr(self.item()?);
            if self.peek().kind == Kind::Comma {
                self.advance();
            } else if self.peek().kind != Kind::Close {
                return Err(wrong(self));
            }
            if self.peek().kind == Kind::Close {
                self.advance();
                break;
            }
        }
        if (parameter == Value::Nothing) == (modulus == Value::Nothing)
            || (third && characteristic == Value::Nothing)
        {
            return Err(wrong(self));
        }
        let value = if third {
            self.ctx
                .call_named(name, &[phi, characteristic, parameter, modulus])?
        } else {
            self.ctx.call_named(name, &[phi, parameter, modulus])?
        };
        let Value::Expr(value) = value else {
            unreachable!("the elliptic constructor returns an expression")
        };
        Ok(value)
    }
}
