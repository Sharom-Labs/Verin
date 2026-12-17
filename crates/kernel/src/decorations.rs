/// Accent and side-script decorations on a symbol, function, or operator.
///
/// Part of identity (x̂ and x are different symbols) and never carry
/// meaning. Marks stack from the symbol outward.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Decorations {
    pub over: Vec<Mark>,
    pub under: Vec<Mark>,
    pub left_superscript: Option<String>,
    pub left_subscript: Option<String>,
    pub primes: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Mark {
    Hat,
    Bar,
    Tilde,
    Dot,
    DoubleDot,
    Arrow,
    Check,
    Breve,
    Ring,
    Line,
}

impl Decorations {
    pub fn is_empty(&self) -> bool {
        self == &Decorations::default()
    }
}
