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
/// header (found once per process). An operation whose C names would
/// collide with one is rejected.
pub fn core_names() -> &'static std::collections::BTreeSet<String> {
    static NAMES: std::sync::OnceLock<std::collections::BTreeSet<String>> =
        std::sync::OnceLock::new();
    NAMES.get_or_init(|| {
        let bytes = super::CORE_HEADER.as_bytes();
        let identifier = |byte: u8| byte.is_ascii_alphanumeric() || byte == b'_';
        let mut names = std::collections::BTreeSet::new();
        let mut index = 0;
        while index < bytes.len() {
            let rest = &bytes[index..];
            let starts = (rest.starts_with(b"cedar_") || rest.starts_with(b"CEDAR_"))
                && (index == 0 || !identifier(bytes[index - 1]));
            if !starts {
                index += 1;
                continue;
            }
            let length = rest.iter().take_while(|&&byte| identifier(byte)).count();
            names.insert(String::from_utf8_lossy(&rest[..length]).into_owned());
            index += length;
        }
        names
    })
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
