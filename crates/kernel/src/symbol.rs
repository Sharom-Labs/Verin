use crate::{Decorations, Expr};

/// Identifies a symbol definition (name, decorations, domain) in a workspace.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SymbolId(pub(crate) u32);

/// How to create a symbol. One name plus decorations means one symbol in a
/// workspace; redefining it with a different domain raises `NameConflict`.
#[derive(Clone, Debug, Default)]
pub struct SymbolOptions {
    pub decorations: Decorations,
    /// The set the symbol belongs to. `None` means `Complexes` (finite
    /// complex numbers, as in Lean). Otherwise a set expression, interpreted
    /// by the registered set implementation.
    pub domain: Option<Expr>,
}

/// A symbol's definition, as stored in its workspace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolDefinition<'w> {
    /// Empty for fresh symbols, which printing names from their origin.
    pub name: &'w str,
    pub decorations: &'w Decorations,
    pub domain: Option<Expr>,
    /// `Some` for symbols made by [`Ctx::fresh_symbol`](crate::Ctx::fresh_symbol).
    pub fresh: Option<FreshOrigin>,
}

/// Where a fresh symbol came from: the content key of the operation call
/// that made it and the index it asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FreshOrigin {
    pub invocation: u128,
    pub local_index: u32,
}
