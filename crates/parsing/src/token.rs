//! Tokens: what the lexer produces and the grammar reads.

use verin_kernel::Decorations;

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Kind {
    /// ASCII decimal digits.
    Integer(String),
    Text(String),
    Dot,
    Name {
        name: String,
        decorations: Decorations,
    },
    /// A character standing for a registered value, such as `ℝ` for `Reals`.
    Reserved {
        character: char,
        name: &'static str,
    },
    /// A superscript run after a value, read back as ASCII: `⁻¹` is `-1`.
    Superscript(String),
    Plus,
    Minus,
    Times,
    Divide,
    /// `^` or `**`.
    Power,
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    Element,
    And,
    Or,
    Not,
    Implies,
    /// `↦`.
    MapsTo,
    /// `→`.
    Approaches,
    /// `#1`, `#2`, ...: a lambda's argument, numbered from 1.
    Slot(u32),
    /// `√`, `∛`, `∜`: the root index.
    Root(i64),
    /// `∂₁`: a derivative along the argument at this position (from 1).
    Partial(u64),
    Open,
    Close,
    /// `[` and `]`, around units: `3 [kg·m/s²]`.
    OpenBracket,
    CloseBracket,
    Comma,
    /// `|`, around a magnitude: `|x|`.
    Bar,
    End,
}

#[derive(Clone, Debug)]
pub(crate) struct Token {
    pub(crate) kind: Kind,
    /// Character positions in the text, from zero.
    pub(crate) start: usize,
    pub(crate) end: usize,
    /// Whitespace characters directly before the token.
    pub(crate) spaces: usize,
}

impl Kind {
    /// True for tokens that begin a value: two values in a row mean a
    /// missing `*`.
    pub(crate) fn starts_value(&self) -> bool {
        matches!(
            self,
            Kind::Integer(_)
                | Kind::Slot(_)
                | Kind::Name { .. }
                | Kind::Reserved { .. }
                | Kind::Open
                | Kind::Root(_)
        )
    }
}
