//! `for_all(x, body)` and `exists(x, body)` inside a lambda.

use verin_kernel::{Error, Expr};

use super::{Kind, Parser};

impl Parser<'_, '_, '_> {
    /// The arguments of a quantifier. The names before the body are the
    /// symbols it binds, also where a lambda around it has a parameter of
    /// the same name: in `(x ↦ for_all(x, x > y))` the inner `x` is not the
    /// parameter.
    pub(super) fn quantifier_arguments(&mut self) -> Result<Vec<Expr>, Error> {
        let mut bound = Vec::new();
        let outer = self.binders.clone();
        while let Kind::Name { name, decorations } = &self.peek().kind
            && self.tokens.get(self.position + 1).map(|token| &token.kind) == Some(&Kind::Comma)
        {
            let (name, decorations) = (name.clone(), decorations.clone());
            self.advance();
            self.advance();
            let symbol = self.name(&name, &decorations)?;
            bound.push(self.leaf(symbol)?);
            // Keep the parameter's place, since slots are counted, but
            // leave it a name no text can spell.
            for binder in self.binders.iter_mut().flatten() {
                if *binder == (name.clone(), decorations.clone()) {
                    binder.0.clear();
                }
            }
        }
        let body = self.list(Kind::Close);
        self.binders = outer;
        bound.extend(body?);
        Ok(bound)
    }
}
