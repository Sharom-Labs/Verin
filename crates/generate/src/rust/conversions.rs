//! Converting arguments to kernel `Value`s and results back.

use std::collections::BTreeSet;

use verin_declarations::{Operation, Type};

/// The conversion helpers in `verin-api`'s `lib.rs` that a result of this
/// type needs imported.
pub(super) fn result_helpers(kind: Type, names: &mut BTreeSet<&'static str>) {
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
            names.insert("into_expression");
        }
        Type::Bool => {
            names.insert("into_bool");
        }
        Type::Truth => {
            names.insert("into_truth");
        }
        Type::Integer => {
            names.insert("into_integer");
        }
        Type::Text => {
            names.insert("into_text");
        }
        Type::Certificate => {
            names.insert("into_certificate");
        }
        Type::IncompletePart => {
            names.insert("IncompletePart");
        }
        Type::Report => {
            names.insert("Report");
        }
        Type::Nothing => {
            names.insert("into_nothing");
        }
        Type::RewriteMethod
        | Type::RingNames
        | Type::RingValues
        | Type::ExpressionOrTuple
        | Type::MatrixInput
        | Type::Cost
        | Type::Budget
        | Type::UnitTarget
        | Type::FloatInput
        | Type::DecimalLiteral => {
            unreachable!("input-only results are rejected by validation")
        }
        Type::Choice(_) => unreachable!("choice results are rejected by validation"),
        Type::List(inner) => {
            names.insert("into_list");
            result_helpers(*inner, names);
        }
        Type::Optional(inner) => result_helpers(*inner, names),
        Type::Mapping(..) => unreachable!("mapping results are rejected by validation"),
    }
}

/// Every parameter as a `Value`, in declaration order, as a bracketed list:
/// on one line for a single argument, one per line otherwise.
pub(super) fn arguments(operation: &Operation) -> String {
    let values: Vec<String> = operation
        .parameters
        .iter()
        .map(|parameter| {
            let place = match (parameter.default, parameter.kind) {
                (Some(_), _) => Place::Owned,
                (
                    None,
                    Type::Text
                    | Type::DecimalLiteral
                    | Type::List(_)
                    | Type::Mapping(..)
                    | Type::Integer
                    | Type::Certificate,
                ) => Place::Reference,
                (None, _) => Place::Owned,
            };
            to_value(
                parameter.kind,
                crate::names::rust_parameter(parameter.name),
                place,
            )
        })
        .collect();
    match values.as_slice() {
        [single] => format!("[{single}]"),
        _ => {
            let lines: Vec<String> = values
                .iter()
                .map(|value| format!("            {value},\n"))
                .collect();
            format!("[\n{}        ]", lines.concat())
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Place {
    /// The expression is a value of the owned type.
    Owned,
    /// The expression is a reference (`&str`, `&[T]`, or `&T`).
    Reference,
}

pub(super) fn to_value(kind: Type, expression: &str, place: Place) -> String {
    let reference = matches!(place, Place::Reference);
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
        | Type::QuantityKind => format!(
            "Value::Expr({}{expression})",
            if reference { "*" } else { "" }
        ),
        Type::Bool => format!(
            "Value::Bool({}{expression})",
            if reference { "*" } else { "" }
        ),
        Type::Truth => format!(
            "Value::Truth({}{expression})",
            if reference { "*" } else { "" }
        ),
        Type::Integer if reference => format!("Value::Integer({expression}.clone())"),
        Type::Integer => format!("Value::Integer({expression})"),
        Type::Text | Type::DecimalLiteral if reference => {
            format!("Value::Text({expression}.to_owned())")
        }
        Type::Text | Type::DecimalLiteral => format!("Value::Text({expression})"),
        Type::Certificate if reference => {
            format!("Value::Certificate(Box::new({expression}.clone()))")
        }
        Type::Certificate => format!("Value::Certificate(Box::new({expression}))"),
        Type::Choice(_) => format!("Value::Text({expression}.name().to_owned())"),
        Type::Report | Type::IncompletePart => {
            unreachable!("report parameters are rejected by validation")
        }
        Type::RewriteMethod | Type::Cost | Type::Budget => format!("{expression}.into_value()"),
        Type::List(inner) if reference => format!(
            "Value::List({expression}.iter().map(|item| {}).collect())",
            to_value(*inner, "item", Place::Reference)
        ),
        Type::List(inner) => format!(
            "Value::List({expression}.into_iter().map(|item| {}).collect())",
            to_value(*inner, "item", Place::Owned)
        ),
        Type::Optional(Type::ExpressionOrTuple) => {
            format!("{expression}.unwrap_or(Value::Nothing)")
        }
        Type::Optional(inner) => format!(
            "match {expression} {{ Some(value) => {}, None => Value::Nothing }}",
            to_value(*inner, "value", place)
        ),
        Type::Mapping(from, to) => format!(
            "Value::List({expression}.{}().map(|(key, value)| Value::List(vec![{}, {}])).collect())",
            if reference { "iter" } else { "into_iter" },
            to_value(*from, "key", place),
            to_value(*to, "value", place)
        ),
        Type::RingNames | Type::RingValues | Type::ExpressionOrTuple | Type::MatrixInput => {
            format!("{expression}.into_value()")
        }
        Type::UnitTarget | Type::FloatInput if reference => format!("{expression}.clone()"),
        Type::UnitTarget | Type::FloatInput => expression.to_owned(),
        Type::Nothing => unreachable!("`Nothing` is only a result type"),
    }
}

/// An expression converting the `Value` in `expression` to the result type,
/// as a `Result`.
pub(super) fn from_value(operation: &Operation, kind: Type, expression: &str) -> String {
    let name = format!("{:?}", operation.name);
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
            format!("into_expression({name}, {expression})")
        }
        Type::Bool => format!("into_bool({name}, {expression})"),
        Type::Truth => format!("into_truth({name}, {expression})"),
        Type::Integer => format!("into_integer({name}, {expression})"),
        Type::Text => format!("into_text({name}, {expression})"),
        Type::Certificate => format!("into_certificate({name}, {expression})"),
        Type::Report => format!("Report::from_value({name}, {expression})"),
        Type::IncompletePart => format!("IncompletePart::from_value({name}, {expression})"),
        Type::Nothing => format!("into_nothing({name}, {expression})"),
        Type::RewriteMethod
        | Type::RingNames
        | Type::RingValues
        | Type::ExpressionOrTuple
        | Type::MatrixInput
        | Type::Cost
        | Type::Budget
        | Type::UnitTarget
        | Type::FloatInput
        | Type::DecimalLiteral => {
            unreachable!("input-only results are rejected by validation")
        }
        Type::Choice(_) => unreachable!("choice results are rejected by validation"),
        Type::List(inner) => format!(
            "into_list({name}, {expression})?.into_iter().map(|item| {}).collect()",
            from_value(operation, *inner, "item")
        ),
        Type::Optional(inner) => {
            let conversion = from_value(operation, *inner, "value");
            if matches!(inner, Type::List(_)) {
                format!(
                    "match {expression} {{ Value::Nothing => Ok(None), value => {{ let items: Result<Vec<_>, Error> = {conversion}; items.map(Some) }} }}"
                )
            } else {
                format!(
                    "match {expression} {{ Value::Nothing => Ok(None), value => {conversion}.map(Some) }}"
                )
            }
        }
        Type::Mapping(..) => unreachable!("mapping results are rejected by validation"),
    }
}
