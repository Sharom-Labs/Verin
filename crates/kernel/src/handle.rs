/// Identifies a workspace within the process.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkspaceId(pub(crate) u16);

/// A handle to an interned node.
///
/// A plain 64-bit value: 16 bits of workspace, 16 bits of generation, and a
/// 32-bit node index. It is `Copy`, crosses the C boundary as a `uint64_t`
/// (and into Lean as a `UInt64`), and is never freed individually: nodes live
/// until their workspace restarts or is dropped. Using a handle from another
/// workspace raises `WorkspaceMismatch`; from an older generation, a stale
/// handle error.
///
/// Two handles are equal exactly when their nodes are structurally equal,
/// because nodes are interned. Handle *values* are not ordered by structure;
/// use [`Ctx::compare`](crate::Ctx::compare) for canonical order.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Expr(pub(crate) u64);

impl Expr {
    /// The raw 64-bit value, for the C API and Lean.
    pub const fn to_bits(self) -> u64 {
        self.0
    }

    /// Rebuilds a handle from its raw value. Validity is checked on use.
    pub const fn from_bits(bits: u64) -> Expr {
        Expr(bits)
    }

    pub(crate) fn new(workspace: WorkspaceId, generation: u16, index: u32) -> Expr {
        Expr((u64::from(workspace.0) << 48) | (u64::from(generation) << 32) | u64::from(index))
    }

    pub(crate) fn workspace(self) -> WorkspaceId {
        WorkspaceId((self.0 >> 48) as u16)
    }

    pub(crate) fn generation(self) -> u16 {
        (self.0 >> 32) as u16
    }

    pub(crate) fn index(self) -> u32 {
        self.0 as u32
    }
}

impl std::fmt::Debug for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Expr(w{} g{} #{})",
            self.workspace().0,
            self.generation(),
            self.index()
        )
    }
}
