//! Every generated name derives mechanically from a declared name.

use verin_declarations::{Area, Operation, Parameter};

/// The Rust and Python identifier for an operation: dots become
/// underscores (`lean.install` becomes `lean_install`).
pub fn identifier(operation: &Operation) -> String {
    operation.name.replace('.', "_")
}

/// A declared parameter in Rust source.
pub fn rust_parameter(name: &str) -> &str {
    if name == "where" { "r#where" } else { name }
}

/// Snake case (with dots) to upper camel case: `equal_to` becomes `EqualTo`.
pub fn camel(name: &str) -> String {
    name.split(['_', '.'])
        .map(|word| {
            let mut characters = word.chars();
            match characters.next() {
                Some(first) => first.to_ascii_uppercase().to_string() + characters.as_str(),
                None => String::new(),
            }
        })
        .collect()
}

/// `PrintOptions` for `print`.
pub fn options_struct(operation: &Operation) -> String {
    format!("{}Options", camel(operation.name))
}

/// `PrintForm` for `print`'s `form`.
pub fn choice_enum(operation: &Operation, parameter: &Parameter) -> String {
    format!("{}{}", camel(operation.name), camel(parameter.name))
}

/// The cached operation identifier: `PRINT`, `EQUAL_TO`.
pub fn cache_static(operation: &Operation) -> String {
    identifier(operation).to_ascii_uppercase()
}

/// The Rust extension trait for an area: `PrintingOperations`.
pub fn area_trait(area: Area) -> String {
    format!("{}Operations", camel(&area.module_name()))
}

/// The Python mixin for an area's methods on `Expression` (receiver
/// `"Expression"`) or `Condition`: `PrintingMethods`,
/// `ConditionsConditionMethods`.
pub fn python_mixin(area: Area, receiver: &str) -> String {
    let area = camel(&area.module_name());
    match receiver {
        "Expression" => format!("{area}Methods"),
        other => format!("{area}{other}Methods"),
    }
}
