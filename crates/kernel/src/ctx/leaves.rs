use verin_arithmetic::{Integer, Rational};

use super::facts::{integer_facts, rational_facts};
use super::hashing::{internal, rational_hash};
use crate::hash::symbol_hash;
use crate::node::{Node, SymbolOrder};
use crate::store::{SymbolKey, SymbolRecord};
use crate::{
    Ctx, Decorations, Error, ErrorKind, Expr, FactBits, Facts, FreshOrigin, FunctionId,
    SymbolDefinition, SymbolId, SymbolOptions,
};

impl<'w> Ctx<'w> {
    pub fn integer(&self, value: Integer) -> Result<Expr, Error> {
        let small = value.to_i64();
        if let Some(small) = small
            && let Some(index) = self.store().small_integer(small)
        {
            return Ok(self.workspace.handle(index));
        }
        let e = self.intern(Node::Integer(value), true, |_, node| match node {
            Node::Integer(value) => Ok(integer_facts(value)),
            _ => unreachable!(),
        })?;
        if let Some(small) = small {
            self.store().remember_small_integer(small, e.index());
        }
        Ok(e)
    }

    /// A rational number; one with denominator 1 is the integer itself.
    pub fn rational(&self, value: Rational) -> Result<Expr, Error> {
        if value.is_integer() {
            return self.integer(value.numerator().clone());
        }
        // Looked up before boxing, so an existing rational costs no
        // allocation.
        let hash = rational_hash(&value);
        if let Some(index) = self.store().find_rational(&value, hash) {
            return Ok(self.workspace.handle(index));
        }
        let node = Node::Rational(Box::new(value));
        self.intern_new(node, hash, true, |_, node| match node {
            Node::Rational(value) => Ok(rational_facts(value.numerator())),
            _ => unreachable!(),
        })
    }

    /// Returns the symbol with this name and decorations, creating it if new.
    /// Raises `NameConflict` if it exists with a different domain.
    pub fn symbol(&self, name: &str, options: SymbolOptions) -> Result<Expr, Error> {
        let plain = options.decorations.is_empty();
        if plain && let Some(existing) = self.store().find_plain_symbol(name) {
            if let Some(domain) = options.domain {
                self.check_handle(domain)?;
            }
            return self.symbol_with_domain(existing, options.domain, name);
        }
        let key = SymbolKey::Named {
            name: name.to_string(),
            decorations: options.decorations,
        };
        let existing = if plain {
            None
        } else {
            self.store().find_symbol(&key)
        };
        self.define_symbol(key, options.domain, name, existing)
    }

    /// The symbol already defined with this name and decorations, whatever
    /// its domain, or `None`. Never creates one (the parser reuses existing
    /// symbols this way).
    pub fn existing_symbol(&self, name: &str, decorations: &Decorations) -> Option<Expr> {
        if decorations.is_empty() {
            self.store().find_plain_symbol(name)
        } else {
            self.store().find_symbol(&SymbolKey::Named {
                name: name.to_string(),
                decorations: decorations.clone(),
            })
        }
    }

    /// Snapshot of the current generation's published symbols, in canonical
    /// identity order. Includes fresh symbols even when no result refers to
    /// them. This is a data-format hook, not an operation in the public schema.
    #[doc(hidden)]
    pub fn workspace_symbols(&self) -> Vec<Expr> {
        let mut symbols = self.store().published_symbols();
        symbols.sort_unstable_by(|&a, &b| self.compare(a, b));
        symbols
    }

    /// A symbol whose identity derives from the current invocation and
    /// `local_index`: identical calls give identical fresh symbols anywhere,
    /// and no global counter exists.
    pub fn fresh_symbol(&self, local_index: u32, options: SymbolOptions) -> Result<Expr, Error> {
        self.restore_fresh_symbol(
            FreshOrigin {
                invocation: self.invocation_digest()?,
                local_index,
            },
            options,
        )
    }

    /// As [`fresh_symbol`](Self::fresh_symbol), where `parts` are part of
    /// the identity too: symbols with different parts are different ones,
    /// whatever their index.
    #[doc(hidden)]
    pub fn fresh_symbol_apart(
        &self,
        parts: &[Expr],
        local_index: u32,
        options: SymbolOptions,
    ) -> Result<Expr, Error> {
        self.restore_fresh_symbol(
            FreshOrigin {
                invocation: self.invocation_digest_apart(parts)?,
                local_index,
            },
            options,
        )
    }

    /// Rebuilds a fresh symbol from its stable content origin in a data format.
    #[doc(hidden)]
    pub fn restore_fresh_symbol(
        &self,
        origin: FreshOrigin,
        options: SymbolOptions,
    ) -> Result<Expr, Error> {
        let FreshOrigin {
            invocation,
            local_index,
        } = origin;
        let key = SymbolKey::Fresh {
            invocation,
            local_index,
            decorations: options.decorations,
        };
        let existing = self.store().find_symbol(&key);
        self.define_symbol(
            key,
            options.domain,
            &format!("fresh symbol {local_index}"),
            existing,
        )
    }

    fn define_symbol(
        &self,
        key: SymbolKey,
        domain: Option<Expr>,
        label: &str,
        existing: Option<Expr>,
    ) -> Result<Expr, Error> {
        let domain_hash = match domain {
            Some(domain) => Some(self.record_of(domain)?.hash()),
            None => None,
        };
        let store = self.store();
        let existing = match existing {
            Some(existing) => existing,
            None => {
                // Facts first: a domain the hook rejects defines nothing.
                let facts = self.symbol_facts(domain)?;
                // Fact-slot hooks may build other symbols, so no lock is held
                // while the node is built; a racing definition of the same
                // key is resolved by `publish_symbol`.
                let hash = symbol_hash(&key, domain_hash);
                let order = SymbolOrder::of(&key);
                let id = store.push_symbol(SymbolRecord {
                    key: key.clone(),
                    domain,
                    hash,
                })?;
                let expr = self.intern(Node::Symbol { id, order }, true, |_, _| Ok(facts))?;
                store.publish_symbol(key, expr)
            }
        };
        self.symbol_with_domain(existing, domain, label)
    }

    fn symbol_with_domain(
        &self,
        existing: Expr,
        domain: Option<Expr>,
        label: &str,
    ) -> Result<Expr, Error> {
        let store = self.store();
        let Node::Symbol { id, .. } = self.record_of(existing)?.node else {
            return Err(internal("symbol table entry is not a symbol"));
        };
        let record = store.symbol(id).ok_or_else(|| internal("unknown symbol"))?;
        if record.domain != domain {
            return Err(Error::new(
                ErrorKind::NameConflict {
                    name: label.to_string(),
                },
                format!(
                    "'{label}' is already defined with a different domain; one name means one symbol in a workspace, so use a new name or a new workspace"
                ),
            ));
        }
        Ok(existing)
    }

    /// The definition behind a symbol node.
    pub fn symbol_definition(&self, id: SymbolId) -> Result<SymbolDefinition<'w>, Error> {
        let record = self.store().symbol(id).ok_or_else(|| {
            Error::new(
                ErrorKind::StaleHandle,
                "this symbol is not defined in the current workspace generation",
            )
        })?;
        Ok(match &record.key {
            SymbolKey::Named { name, decorations } => SymbolDefinition {
                name,
                decorations,
                domain: record.domain,
                fresh: None,
            },
            SymbolKey::Fresh {
                invocation,
                local_index,
                decorations,
            } => SymbolDefinition {
                name: "",
                decorations,
                domain: record.domain,
                fresh: Some(FreshOrigin {
                    invocation: *invocation,
                    local_index: *local_index,
                }),
            },
        })
    }

    pub fn function_value(&self, function: FunctionId) -> Result<Expr, Error> {
        self.registered(function)?;
        self.intern(Node::Function(function), true, |_, _| Ok(Facts::default()))
    }

    /// Argument `index` of the enclosing lambda. Like a symbol without a
    /// declared domain, it stands for a finite complex number (Lean's
    /// `fun z : ℂ => ...`), so a lambda body is canonical like any other
    /// expression: `#1 ↦ -1·(2·#1)` is `#1 ↦ -2·#1`.
    pub fn slot(&self, index: u32) -> Result<Expr, Error> {
        self.intern(Node::Slot(index), true, |ctx, _| ctx.symbol_facts(None))
    }

    /// An anonymous function of `arity` arguments; `body` refers to them
    /// with `slot(0)`, `slot(1)`, and so on. Guards inside the body stay
    /// there: they mention the arguments the lambda binds.
    pub fn lambda(&self, arity: u32, body: Expr) -> Result<Expr, Error> {
        self.check_handle(body)?;
        self.intern(Node::Lambda { arity, body }, true, |ctx, _| {
            let bits = ctx.contained_bits(std::iter::once(body))?;
            Ok(Facts {
                bits: FactBits(bits),
                ..Facts::default()
            })
        })
    }

    pub(crate) fn registered(
        &self,
        function: FunctionId,
    ) -> Result<&'w crate::FunctionDescriptor, Error> {
        Ok(&self.registered_entry(function)?.descriptor)
    }

    #[inline]
    pub(crate) fn registered_entry(
        &self,
        function: FunctionId,
    ) -> Result<&'w crate::registry::FunctionEntry, Error> {
        self.registry().function_entry(function).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!("function #{} is not registered; the crate that owns it must be linked and registered", function.0),
            )
        })
    }
}
