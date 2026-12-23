//! How declared types appear in Rust signatures.

use std::collections::BTreeSet;

use verin_declarations::{Operation, Parameter, Type};

use crate::names::{choice_enum, options_struct};

/// The `verin-kernel` types a signature with this type needs imported.
pub(super) fn kernel_names(kind: Type, names: &mut BTreeSet<&'static str>) {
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
        | Type::QuantityKind => {
            names.insert("Expr");
        }
        Type::RingNames
        | Type::RingValues
        | Type::ExpressionOrTuple
        | Type::MatrixInput
        | Type::UnitTarget
        | Type::FloatInput
        | Type::DecimalLiteral => {}
        Type::Truth => {
            names.insert("Truth");
        }
        // Needs `verin-kernel` to re-export `Integer` (an open question).
        Type::Integer => {
            names.insert("Integer");
        }
        Type::Certificate => {
            names.insert("Certificate");
        }
        Type::List(inner) | Type::Optional(inner) => kernel_names(*inner, names),
        Type::Mapping(from, to) => {
            kernel_names(*from, names);
            kernel_names(*to, names);
        }
        Type::Report | Type::IncompletePart => {}
        Type::RewriteMethod
        | Type::Cost
        | Type::Budget
        | Type::Bool
        | Type::Text
        | Type::Nothing
        | Type::Choice(_) => {}
    }
}

/// The choices of a choice-typed parameter, possibly inside a list or an
/// optional.
pub(super) fn choices(kind: Type) -> Option<&'static [&'static str]> {
    match kind {
        Type::Choice(choices) => Some(choices),
        Type::List(inner) | Type::Optional(inner) => choices(*inner),
        Type::Mapping(from, to) => choices(*from).or_else(|| choices(*to)),
        _ => None,
    }
}

/// The type of a required argument: small `Copy` values by value, the rest
/// by reference.
pub(crate) fn argument_type(operation: &Operation, parameter: &Parameter) -> String {
    match parameter.kind {
        Type::Text | Type::DecimalLiteral => "&str".to_owned(),
        Type::RingNames => "impl crate::RingNames".to_owned(),
        Type::RingValues => "impl crate::RingValues".to_owned(),
        Type::MatrixInput => "impl crate::MatrixInput".to_owned(),
        Type::ExpressionOrTuple => "impl crate::ExpressionOrTuple".to_owned(),
        Type::List(inner) => format!("&[{}]", owned_type(operation, parameter, *inner)),
        Type::Mapping(from, to) => format!(
            "&[({}, {})]",
            owned_type(operation, parameter, *from),
            owned_type(operation, parameter, *to)
        ),
        Type::Integer | Type::Certificate => {
            format!("&{}", owned_type(operation, parameter, parameter.kind))
        }
        kind => owned_type(operation, parameter, kind),
    }
}

pub(crate) fn owned_type(operation: &Operation, parameter: &Parameter, kind: Type) -> String {
    match kind {
        Type::Choice(_) => choice_enum(operation, parameter),
        Type::RewriteMethod => "crate::CustomMethod".to_owned(),
        Type::Cost => "crate::Cost".to_owned(),
        Type::Budget => "crate::Budget".to_owned(),
        Type::List(inner) => format!("Vec<{}>", owned_type(operation, parameter, *inner)),
        Type::Optional(inner) => format!("Option<{}>", owned_type(operation, parameter, *inner)),
        Type::Mapping(from, to) => format!(
            "Vec<({}, {})>",
            owned_type(operation, parameter, *from),
            owned_type(operation, parameter, *to)
        ),
        other => plain_type(other).to_owned(),
    }
}

pub(super) fn result_type(kind: Type) -> String {
    match kind {
        Type::List(inner) => format!("Vec<{}>", result_type(*inner)),
        Type::Optional(inner) => format!("Option<{}>", result_type(*inner)),
        Type::Mapping(..) => unreachable!("mapping results are rejected by validation"),
        other => plain_type(other).to_owned(),
    }
}

pub(super) fn plain_type(kind: Type) -> &'static str {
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
        | Type::QuantityKind => "Expr",
        Type::Bool => "bool",
        Type::Truth => "Truth",
        Type::Integer => "Integer",
        Type::Text => "String",
        Type::RingNames
        | Type::RingValues
        | Type::ExpressionOrTuple
        | Type::MatrixInput
        | Type::UnitTarget
        | Type::FloatInput => "Value",
        Type::DecimalLiteral => "String",
        Type::Certificate => "Certificate",
        Type::Report => "Report",
        Type::IncompletePart => "IncompletePart",
        Type::Nothing => "()",
        Type::RewriteMethod => unreachable!("rewrite method results are rejected by validation"),
        Type::Cost => unreachable!("cost results are rejected by validation"),
        Type::Budget => unreachable!("budget results are rejected by validation"),
        Type::Choice(_) => unreachable!("choice results are rejected by validation"),
        Type::List(_) | Type::Optional(_) | Type::Mapping(..) => {
            unreachable!("not a plain type")
        }
    }
}

/// Names of generated Rust types and methods, for collision checks.
pub fn generated_type_names(operation: &Operation) -> Vec<String> {
    let mut names = vec![options_struct(operation)];
    for parameter in operation.parameters {
        if choices(parameter.kind).is_some() {
            names.push(choice_enum(operation, parameter));
        }
    }
    names
}

/// Whether a result type contains a choice, which the Rust mapping does
/// not support yet (the engine returns exact names as text instead).
pub fn result_has_choice(kind: Type) -> bool {
    choices(kind).is_some()
}
