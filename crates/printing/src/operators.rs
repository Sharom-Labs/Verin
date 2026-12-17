//! Which built-in function a call is, for the operators every form prints
//! specially. Anything else prints as a call by its registered name.

use cedar_kernel::{BuiltinFunction, FunctionId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operator {
    Add,
    Multiply,
    Power,
    Relation(Relation),
    And,
    Or,
    Not,
    Implies,
    Hold,
    Tuple,
    True,
    False,
    /// `abs`: `|x|` in the one-line and LaTeX forms, `abs(x)` in code.
    Magnitude,
    /// Printed as a call: `sin(x)`, `for_all(x, c)`.
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Relation {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    Element,
}

const TABLE: [(BuiltinFunction, Operator); 19] = [
    (BuiltinFunction::Add, Operator::Add),
    (BuiltinFunction::Multiply, Operator::Multiply),
    (BuiltinFunction::Power, Operator::Power),
    (BuiltinFunction::Equal, Operator::Relation(Relation::Equal)),
    (
        BuiltinFunction::NotEqual,
        Operator::Relation(Relation::NotEqual),
    ),
    (BuiltinFunction::Less, Operator::Relation(Relation::Less)),
    (
        BuiltinFunction::LessOrEqual,
        Operator::Relation(Relation::LessOrEqual),
    ),
    (
        BuiltinFunction::Greater,
        Operator::Relation(Relation::Greater),
    ),
    (
        BuiltinFunction::GreaterOrEqual,
        Operator::Relation(Relation::GreaterOrEqual),
    ),
    (
        BuiltinFunction::Element,
        Operator::Relation(Relation::Element),
    ),
    (BuiltinFunction::And, Operator::And),
    (BuiltinFunction::Or, Operator::Or),
    (BuiltinFunction::Not, Operator::Not),
    (BuiltinFunction::Implies, Operator::Implies),
    (BuiltinFunction::Hold, Operator::Hold),
    (BuiltinFunction::Tuple, Operator::Tuple),
    (BuiltinFunction::True, Operator::True),
    (BuiltinFunction::False, Operator::False),
    (BuiltinFunction::Magnitude, Operator::Magnitude),
];

pub(crate) fn classify(function: FunctionId) -> Operator {
    for (builtin, operator) in TABLE {
        if builtin.id() == function {
            return operator;
        }
    }
    Operator::Other
}

/// Binding strength, loosest first. A child printed where a stronger level
/// is required gets parentheses.
pub(crate) mod level {
    pub(crate) const GUARD: u8 = 0;
    pub(crate) const IMPLIES: u8 = 1;
    pub(crate) const OR: u8 = 2;
    pub(crate) const AND: u8 = 3;
    pub(crate) const NOT: u8 = 4;
    pub(crate) const RELATION: u8 = 5;
    pub(crate) const SUM: u8 = 6;
    /// Products, quotients, and a leading minus sign.
    pub(crate) const PRODUCT: u8 = 7;
    pub(crate) const POWER: u8 = 8;
    pub(crate) const ATOM: u8 = 9;
}
