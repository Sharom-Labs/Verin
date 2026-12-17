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
