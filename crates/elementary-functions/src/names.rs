//! The named functions this crate registers beyond the kernel's built-ins:
//! the inverse trigonometric functions, `arctan2`, and the hyperbolic
//! functions and their inverses (names pending approval). Named functions
//! have identity by name, so a node is recognized through its descriptor.

use cedar_kernel::{Ctx, Error, ErrorKind, Expr, FunctionId, NodeView};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Named {
    Arcsin,
    Arccos,
    Arctan,
    Arctan2,
    Sinh,
    Cosh,
    Tanh,
    Arsinh,
    Arcosh,
    Artanh,
}

impl Named {
    pub(crate) const ALL: [Named; 10] = [
        Named::Arcsin,
        Named::Arccos,
        Named::Arctan,
        Named::Arctan2,
        Named::Sinh,
        Named::Cosh,
        Named::Tanh,
        Named::Arsinh,
        Named::Arcosh,
        Named::Artanh,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Named::Arcsin => "arcsin",
            Named::Arccos => "arccos",
            Named::Arctan => "arctan",
            Named::Arctan2 => "arctan2",
            Named::Sinh => "sinh",
            Named::Cosh => "cosh",
            Named::Tanh => "tanh",
            Named::Arsinh => "arsinh",
            Named::Arcosh => "arcosh",
            Named::Artanh => "artanh",
        }
    }

    /// Defined everywhere on ℂ (see docs/design/elementary-function-rules.md):
    /// all but `arctan` (`z ≠ ±i`), `arctan2` (real, not both zero), `tanh`
    /// (`cosh z ≠ 0`), and `artanh` (`z ≠ ±1`).
    pub(crate) fn is_total(self) -> bool {
        matches!(
            self,
            Named::Arcsin
                | Named::Arccos
                | Named::Sinh
                | Named::Cosh
                | Named::Arsinh
                | Named::Arcosh
        )
    }

    pub(crate) fn arity(self) -> u32 {
        if self == Named::Arctan2 { 2 } else { 1 }
    }

    /// Which named function `function` is: an undecorated function of one
    /// of these names.
    pub(crate) fn of(ctx: &Ctx<'_>, function: FunctionId) -> Option<Named> {
        let descriptor = ctx.registry().function_descriptor(function)?;
        if !descriptor.decorations.is_empty() {
            return None;
        }
        Named::ALL
            .into_iter()
            .find(|named| named.name() == descriptor.name)
    }

    /// The function and arguments when `e` is a call of a named function.
    pub(crate) fn call_of<'w>(
        ctx: &Ctx<'w>,
        e: Expr,
    ) -> Result<Option<(Named, &'w [Expr])>, Error> {
        Ok(match ctx.view(e)? {
            NodeView::Call {
                function,
                arguments,
            } => Named::of(ctx, function).map(|named| (named, arguments)),
            _ => None,
        })
    }

    pub(crate) fn id(self, ctx: &Ctx<'_>) -> Result<FunctionId, Error> {
        ctx.registry().function(self.name()).ok_or_else(|| {
            Error::new(
                ErrorKind::Internal,
                format!(
                    "internal error: the function '{}' is not registered; please report this bug",
                    self.name()
                ),
            )
        })
    }

    /// Constructs the call `self(arguments)`.
    pub(crate) fn call(self, ctx: &Ctx<'_>, arguments: &[Expr]) -> Result<Expr, Error> {
        ctx.construct(self.id(ctx)?, arguments)
    }
}
