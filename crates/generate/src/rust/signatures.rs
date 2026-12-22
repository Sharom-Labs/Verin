//! Each area's table of declared parameter types, so a binding's generic
//! entry point can convert arguments by type (a Python `int` is an Integer
//! expression for an expression parameter, an exact integer for an
//! `Integer` parameter).

use std::fmt::Write as _;

use verin_declarations::{Area, Operation, Type};

pub(super) fn index(areas: &[(Area, Vec<&Operation>)]) -> String {
    let mut rows: Vec<_> = areas
        .iter()
        .flat_map(|(area, operations)| {
            operations
                .iter()
                .enumerate()
                .map(|(local, operation)| (operation.name, area.module_name(), local))
        })
        .enumerate()
        .collect();
    rows.sort_unstable_by_key(|(_, (name, _, _))| *name);
    let mut out = String::from(
        "\n/// Signature and declaration ordinal, sorted by exact operation name.\n\
         pub(crate) static SIGNATURES_BY_NAME: &[(&crate::OperationSignature, usize)] = &[\n",
    );
    for (ordinal, (_, area, local)) in rows {
        writeln!(
            out,
            "    (&{area}::OPERATION_SIGNATURES[{local}], {ordinal}),"
        )
        .unwrap();
    }
    out.push_str("];\n");
    out
}

pub(super) fn table(operations: &[&Operation]) -> String {
    let mut out = String::from(
        "\n/// The declared parameter types of this area's operations, for bindings.\n",
    );
    out.push_str("pub(crate) const OPERATION_SIGNATURES: &[crate::OperationSignature] = &[\n");
    for operation in operations {
        let parameters: Vec<String> = operation
            .parameters
            .iter()
            .map(|parameter| parameter_type(parameter.kind))
            .collect();
        writeln!(
            out,
            "    crate::OperationSignature {{ name: {:?}, parameters: &[{}], pending_class: {}, result: {} }},",
            operation.name,
            parameters.join(", "),
            match operation.result {
                Type::Matrix => "crate::PendingClass::Matrix",
                Type::Solution => "crate::PendingClass::Solution",
                    Type::SeriesExpansion => "crate::PendingClass::SeriesExpansion",
                    Type::MathSequence => "crate::PendingClass::MathSequence",
                    Type::Subspace => "crate::PendingClass::Subspace",
                    Type::RowReduction => "crate::PendingClass::RowReduction",
                _ => "crate::PendingClass::Expression",
            },
            result_kind(operation.result),
        )
        .unwrap();
    }
    out.push_str("];\n");
    out
}

pub(super) fn result_kind(kind: Type) -> &'static str {
    if kind.is_expression() {
        "crate::CallResultKind::Expression"
    } else if kind == Type::Truth {
        "crate::CallResultKind::Truth"
    } else {
        "crate::CallResultKind::Other"
    }
}

fn parameter_type(kind: Type) -> String {
    let prefix = "crate::ParameterType::";
    match kind {
        Type::Expression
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
            format!("{prefix}Expression")
        }
        Type::Condition => format!("{prefix}Condition"),
        Type::Bool => format!("{prefix}Bool"),
        Type::Truth => format!("{prefix}Truth"),
        Type::Integer => format!("{prefix}Integer"),
        Type::Report | Type::IncompletePart => {
            unreachable!("report parameters are rejected by validation")
        }
        Type::RewriteMethod => format!("{prefix}RewriteMethod"),
        Type::Cost => format!("{prefix}Cost"),
        Type::Budget => format!("{prefix}Budget"),
        Type::Text => format!("{prefix}Text"),
        Type::DecimalLiteral => format!("{prefix}DecimalLiteral"),
        Type::FloatInput => format!("{prefix}FloatInput"),
        Type::RingNames => format!("{prefix}RingNames"),
        Type::RingValues => format!("{prefix}RingValues"),
        Type::MatrixInput => format!("{prefix}MatrixInput"),
        Type::PatternMatch => format!("{prefix}PatternMatch"),
        Type::ExpressionOrTuple => format!("{prefix}ExpressionOrTuple"),
        Type::UnitTarget => format!("{prefix}UnitTarget"),
        Type::Certificate => format!("{prefix}Certificate"),
        Type::Nothing => format!("{prefix}Nothing"),
        Type::List(inner) => format!("{prefix}List(&{})", parameter_type(*inner)),
        Type::Optional(inner) => format!("{prefix}Optional(&{})", parameter_type(*inner)),
        Type::Mapping(from, to) => format!(
            "{prefix}Mapping(&{}, &{})",
            parameter_type(*from),
            parameter_type(*to)
        ),
        Type::Choice(choices) => {
            let quoted: Vec<String> = choices.iter().map(|choice| format!("{choice:?}")).collect();
            format!("{prefix}Choice(&[{}])", quoted.join(", "))
        }
    }
}
