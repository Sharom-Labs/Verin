//! C names, derived mechanically from declared names.

use cedar_declarations::{Operation, Parameter};

use crate::names::identifier;

/// `cedar_simplify`.
pub fn function(operation: &Operation) -> String {
    format!("cedar_{}", identifier(operation))
}

/// `cedar_simplify_lazy`.
pub fn lazy_function(operation: &Operation) -> String {
    format!("cedar_{}_lazy", identifier(operation))
}

/// `cedar_to_text_options`.
pub fn options_struct(operation: &Operation) -> String {
    format!("cedar_{}_options", identifier(operation))
}

/// `cedar_to_text_options_init`.
pub fn options_init(operation: &Operation) -> String {
    format!("cedar_{}_options_init", identifier(operation))
}

/// The choice type: `cedar_to_text_form`.
pub fn choice_type(operation: &Operation, parameter: &Parameter) -> String {
    format!("cedar_{}_{}", identifier(operation), parameter.name)
}

/// A choice constant: `CEDAR_TO_TEXT_FORM_LATEX`.
pub fn choice_constant(operation: &Operation, parameter: &Parameter, choice: &str) -> String {
    format!(
        "{}_{}",
        choice_type(operation, parameter).to_ascii_uppercase(),
        choice.replace('.', "_").to_ascii_uppercase()
    )
}

/// The constant for an absent optional choice: `CEDAR_TO_TEXT_FORM_ABSENT`.
pub fn choice_absent(operation: &Operation, parameter: &Parameter) -> String {
    format!(
        "{}_ABSENT",
        choice_type(operation, parameter).to_ascii_uppercase()
    )
}

/// The Rust helper reading a choice number: `to_text_form`.
pub fn choice_reader(operation: &Operation, parameter: &Parameter) -> String {
    format!("{}_{}", identifier(operation), parameter.name)
}

/// The Rust helper reading an options struct: `to_text_options`.
pub fn options_reader(operation: &Operation) -> String {
    format!("{}_options", identifier(operation))
}

/// Every C name an operation adds to the header, for collision checks.
pub fn all(operation: &Operation) -> Vec<String> {
    let mut names = vec![
        function(operation),
        options_struct(operation),
        options_init(operation),
    ];
    if operation.lazy != cedar_declarations::LazyForm::No {
        names.push(lazy_function(operation));
    }
    for parameter in operation.parameters {
        if let super::shapes::Argument::Choice { choices, optional } =
            super::shapes::argument(parameter.kind)
        {
            names.push(choice_type(operation, parameter));
            for choice in choices {
                names.push(choice_constant(operation, parameter, choice));
            }
            if optional {
                names.push(choice_absent(operation, parameter));
            }
        }
    }
    names
}

/// Every `cedar_` and `CEDAR_` identifier in the hand-written core of the
/// header. An operation whose C names would collide with one is rejected.
pub fn core_names() -> std::collections::BTreeSet<String> {
    let mut names = std::collections::BTreeSet::new();
    let text = super::CORE_HEADER;
    let bytes = text.as_bytes();
    let mut start = 0;
    while start < bytes.len() {
        let rest = &text[start..];
        let at = match (rest.find("cedar_"), rest.find("CEDAR_")) {
            (Some(a), Some(b)) => a.min(b),
            (Some(a), None) | (None, Some(a)) => a,
            (None, None) => break,
        };
        let begin = start + at;
        let end = text[begin..]
            .find(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
            .map_or(text.len(), |length| begin + length);
        let preceded =
            begin > 0 && (bytes[begin - 1].is_ascii_alphanumeric() || bytes[begin - 1] == b'_');
        if !preceded {
            names.insert(text[begin..end].to_owned());
        }
        start = end;
    }
    names
}

/// Words C or C++ reserve, which cannot name a parameter or field.
const RESERVED: &[&str] = &[
    "alignas",
    "alignof",
    "and",
    "and_eq",
    "asm",
    "auto",
    "bitand",
    "bitor",
    "bool",
    "break",
    "case",
    "catch",
    "char",
    "class",
    "compl",
    "concept",
    "const",
    "consteval",
    "constexpr",
    "constinit",
    "const_cast",
    "continue",
    "co_await",
    "co_return",
    "co_yield",
    "decltype",
    "default",
    "delete",
    "do",
    "double",
    "dynamic_cast",
    "else",
    "enum",
    "explicit",
    "export",
    "extern",
    "false",
    "float",
    "for",
    "friend",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "mutable",
    "namespace",
    "new",
    "noexcept",
    "not",
    "not_eq",
    "nullptr",
    "operator",
    "or",
    "or_eq",
    "private",
    "protected",
    "public",
    "register",
    "reinterpret_cast",
    "requires",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "static_assert",
    "static_cast",
    "struct",
    "switch",
    "template",
    "this",
    "thread_local",
    "throw",
    "true",
    "try",
    "typedef",
    "typeid",
    "typename",
    "union",
    "unsigned",
    "using",
    "virtual",
    "void",
    "volatile",
    "wchar_t",
    "while",
    "xor",
    "xor_eq",
];

/// A declared parameter name as a C parameter or field: itself, or with
/// `_value` appended when C or C++ reserves it (`default` becomes
/// `default_value`).
pub fn parameter(name: &str) -> String {
    if RESERVED.contains(&name) {
        format!("{name}_value")
    } else {
        name.to_owned()
    }
}
