//! How each declared type crosses the C boundary.
//!
//! | Declared | C argument | C result |
//! |---|---|---|
//! | expression, condition | `verin_expression` | `verin_expression*` |
//! | integer | `int64_t` | `verin_expression*` (an integer expression, exact) |
//! | bool | `bool` | `bool*` |
//! | truth | `verin_truth` | `verin_truth*` |
//! | text | `const char*` and `size_t` length | `char**` and `size_t*` (freed with `verin_text_free`) |
//! | choice | an `int32_t` constant per choice, from 1 | (not allowed) |
//! | optional expression, condition | `verin_expression`, 0 when absent | the same |
//! | optional text, choice | null text, choice 0 when absent | a value |
//! | anything else | `const verin_value*` (null when optional and absent) | `verin_value**` |

use verin_declarations::Type;

/// The C shape of an argument or option.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Argument {
    Expression {
        optional: bool,
    },
    Integer,
    Bool,
    Truth,
    Text {
        optional: bool,
    },
    Choice {
        optional: bool,
        choices: &'static [&'static str],
    },
    Value {
        optional: bool,
    },
}

pub fn argument(kind: Type) -> Argument {
    match kind {
        Type::Expression
        | Type::PatternMatch
        | Type::Matrix
        | Type::Vector
        | Type::Covector
        | Type::Point
        | Type::Frame
        | Type::Coordinates
        | Type::Curve
        | Type::Rotation
        | Type::RigidTransform
        | Type::AffineTransform
        | Type::Scaling
        | Type::Solution
        | Type::SetExpression
        | Type::Interval
        | Type::FiniteSet
        | Type::ImageSet
        | Type::SeriesExpansion
        | Type::MathSequence
        | Type::Subspace
        | Type::RowReduction
        | Type::Eigenspace
        | Type::EigenDecomposition
        | Type::JordanDecomposition
        | Type::MatrixDecomposition
        | Type::Condition
        | Type::Operator
        | Type::Float
        | Type::Approximation
        | Type::NamedConstant
        | Type::ComplexInterval
        | Type::Enclosure
        | Type::NoLimit
        | Type::SequencePatternVariable
        | Type::Function
        | Type::Rule
        | Type::OffsetScale
        | Type::QuantityKind => Argument::Expression { optional: false },
        Type::Integer => Argument::Integer,
        Type::Bool => Argument::Bool,
        Type::Truth => Argument::Truth,
        Type::Text | Type::DecimalLiteral => Argument::Text { optional: false },
        Type::Choice(choices) => Argument::Choice {
            optional: false,
            choices,
        },
        Type::Optional(inner) => match *inner {
            Type::Expression
            | Type::PatternMatch
            | Type::Matrix
            | Type::Vector
            | Type::Covector
            | Type::Point
            | Type::Frame
            | Type::Coordinates
            | Type::Curve
            | Type::Rotation
            | Type::RigidTransform
            | Type::AffineTransform
            | Type::Scaling
            | Type::Solution
            | Type::SetExpression
            | Type::Interval
            | Type::FiniteSet
            | Type::ImageSet
            | Type::SeriesExpansion
            | Type::MathSequence
            | Type::Subspace
            | Type::RowReduction
            | Type::Eigenspace
            | Type::EigenDecomposition
            | Type::JordanDecomposition
            | Type::MatrixDecomposition
            | Type::Condition
            | Type::Operator
            | Type::Float
            | Type::Approximation
            | Type::NamedConstant
            | Type::ComplexInterval
            | Type::Enclosure
            | Type::NoLimit
            | Type::SequencePatternVariable
            | Type::Function
            | Type::Rule
            | Type::OffsetScale
            | Type::QuantityKind => Argument::Expression { optional: true },
            Type::Text => Argument::Text { optional: true },
            Type::Choice(choices) => Argument::Choice {
                optional: true,
                choices,
            },
            _ => Argument::Value { optional: true },
        },
        Type::Report
        | Type::RewriteMethod
        | Type::IncompletePart
        | Type::Cost
        | Type::Budget
        | Type::List(_)
        | Type::Mapping(..)
        | Type::Certificate
        | Type::Nothing
        | Type::RingNames
        | Type::RingValues
        | Type::ExpressionOrTuple
        | Type::MatrixInput
        | Type::FloatInput
        | Type::UnitTarget => Argument::Value { optional: false },
    }
}

/// The C shape of a result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    /// An expression handle; `integer` results are made into integer
    /// expressions.
    Expression {
        optional: bool,
        integer: bool,
    },
    Bool,
    Truth,
    Text,
    Value,
    Nothing,
}

pub fn output(kind: Type) -> Output {
    match kind {
        Type::Expression
        | Type::PatternMatch
        | Type::Matrix
        | Type::Vector
        | Type::Covector
        | Type::Point
        | Type::Frame
        | Type::Coordinates
        | Type::Curve
        | Type::Rotation
        | Type::RigidTransform
        | Type::AffineTransform
        | Type::Scaling
        | Type::Solution
        | Type::SetExpression
        | Type::Interval
        | Type::FiniteSet
        | Type::ImageSet
        | Type::SeriesExpansion
        | Type::MathSequence
        | Type::Subspace
        | Type::RowReduction
        | Type::Eigenspace
        | Type::EigenDecomposition
        | Type::JordanDecomposition
        | Type::MatrixDecomposition
        | Type::Condition
        | Type::Operator
        | Type::Float
        | Type::Approximation
        | Type::NamedConstant
        | Type::ComplexInterval
        | Type::Enclosure
        | Type::NoLimit
        | Type::SequencePatternVariable
        | Type::Function
        | Type::Rule
        | Type::OffsetScale
        | Type::QuantityKind => Output::Expression {
            optional: false,
            integer: false,
        },
        Type::Integer => Output::Expression {
            optional: false,
            integer: true,
        },
        Type::Optional(
            Type::Expression
            | Type::PatternMatch
            | Type::Matrix
            | Type::Vector
            | Type::Covector
            | Type::Point
            | Type::Frame
            | Type::Coordinates
            | Type::Curve
            | Type::Rotation
            | Type::RigidTransform
            | Type::AffineTransform
            | Type::Scaling
            | Type::Solution
            | Type::SetExpression
            | Type::Interval
            | Type::FiniteSet
            | Type::ImageSet
            | Type::SeriesExpansion
            | Type::MathSequence
            | Type::Subspace
            | Type::RowReduction
            | Type::Eigenspace
            | Type::EigenDecomposition
            | Type::JordanDecomposition
            | Type::MatrixDecomposition
            | Type::Condition
            | Type::Operator
            | Type::Float
            | Type::Approximation
            | Type::NamedConstant
            | Type::ComplexInterval
            | Type::Enclosure
            | Type::NoLimit
            | Type::SequencePatternVariable
            | Type::Function
            | Type::Rule
            | Type::OffsetScale
            | Type::QuantityKind,
        ) => Output::Expression {
            optional: true,
            integer: false,
        },
        Type::Optional(Type::Integer) => Output::Expression {
            optional: true,
            integer: true,
        },
        Type::Bool => Output::Bool,
        Type::Truth => Output::Truth,
        Type::Text => Output::Text,
        Type::Nothing => Output::Nothing,
        _ => Output::Value,
    }
}

/// The type's spelling in the C API's description of operations:
/// `list[expression]`, `optional[choice[pretty, latex, code, pretty_ascii]]`.
pub fn spelling(kind: Type) -> String {
    match kind {
        Type::Expression
        | Type::PatternMatch
        | Type::Matrix
        | Type::Vector
        | Type::Covector
        | Type::Point
        | Type::Frame
        | Type::Coordinates
        | Type::Curve
        | Type::Rotation
        | Type::RigidTransform
        | Type::AffineTransform
        | Type::Scaling
        | Type::Solution
        | Type::SetExpression
        | Type::Interval
        | Type::FiniteSet
        | Type::ImageSet
        | Type::SeriesExpansion
        | Type::MathSequence
        | Type::Subspace
        | Type::RowReduction
        | Type::Eigenspace
        | Type::EigenDecomposition
        | Type::JordanDecomposition
        | Type::MatrixDecomposition
        | Type::NamedConstant => "expression".to_owned(),
        Type::Condition => "condition".to_owned(),
        Type::Operator => "operator".to_owned(),
        Type::Bool => "bool".to_owned(),
        Type::Truth => "truth".to_owned(),
        Type::Integer => "integer".to_owned(),
        Type::Report => "report".to_owned(),
        Type::RewriteMethod => "ordered rule set".to_owned(),
        Type::IncompletePart => "incomplete_part".to_owned(),
        Type::Cost => "cost".to_owned(),
        Type::Budget => "budget".to_owned(),
        Type::Text => "text".to_owned(),
        Type::Float => "float".to_owned(),
        Type::Approximation => "approximation".to_owned(),
        Type::Rule => "rule".to_owned(),
        Type::SequencePatternVariable => "sequence pattern variable".to_owned(),
        Type::Function => "function".to_owned(),
        Type::NoLimit => "no_limit".to_owned(),
        Type::OffsetScale => "offset_scale".to_owned(),
        Type::QuantityKind => "quantity_kind".to_owned(),
        Type::UnitTarget => "unit_target".to_owned(),
        Type::DecimalLiteral => "decimal_literal".to_owned(),
        Type::FloatInput => "float_input".to_owned(),
        Type::RingNames => "ring_names".to_owned(),
        Type::RingValues => "ring_values".to_owned(),
        Type::MatrixInput => "matrix_input".to_owned(),
        Type::ExpressionOrTuple => "expression_or_tuple".to_owned(),
        Type::ComplexInterval => "complex_interval".to_owned(),
        Type::Enclosure => "enclosure".to_owned(),
        Type::Certificate => "certificate".to_owned(),
        Type::Nothing => "nothing".to_owned(),
        Type::List(inner) => format!("list[{}]", spelling(*inner)),
        Type::Optional(inner) => format!("optional[{}]", spelling(*inner)),
        Type::Mapping(from, to) => format!("mapping[{}, {}]", spelling(*from), spelling(*to)),
        Type::Choice(choices) => format!("choice[{}]", choices.join(", ")),
    }
}
