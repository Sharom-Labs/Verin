//! The Rust side of the C functions, in `verin-c`: one file per area with
//! each operation's options struct (`#[repr(C)]`, mirroring the header),
//! its init function, the typed function and its lazy form, and the
//! operation's description for the generic entry point.

use std::fmt::Write as _;

use verin_declarations::{Area, DefaultValue, LazyForm, Operation, Parameter, Type};

use super::names;
use super::shapes::{self, Argument, Output};
use crate::names::{camel, choice_enum, identifier, options_struct as rust_options};
use crate::rust::{rust_argument_type, rust_owned_type};
use crate::{OutputFile, rust::HEADER};

pub const DIRECTORY: &str = "crates/c/src/generated";

pub fn outputs(areas: &[(Area, Vec<&Operation>)]) -> Vec<OutputFile> {
    let mut files: Vec<OutputFile> = areas
        .iter()
        .map(|(area, operations)| OutputFile {
            path: format!("{DIRECTORY}/{}.rs", area.module_name()),
            contents: area_file(*area, operations),
        })
        .collect();
    files.push(OutputFile {
        path: format!("{DIRECTORY}/mod.rs"),
        contents: module_file(areas),
    });
    files
}

fn module_file(areas: &[(Area, Vec<&Operation>)]) -> String {
    let mut out = String::from(HEADER);
    out.push_str(
        "\n//! The generated C functions, one module per area that declares operations.\n\n",
    );
    for (area, _) in areas {
        writeln!(out, "mod {};", area.module_name()).unwrap();
    }
    out.push('\n');
    for (area, _) in areas {
        writeln!(out, "pub use {}::*;", area.module_name()).unwrap();
    }
    out.push_str("\n/// Each area's operation descriptions, in area order.\n");
    out.push_str("pub(crate) const OPERATIONS: &[&[crate::operations::OperationInfo]] = &[\n");
    for (area, _) in areas {
        writeln!(out, "    {}::OPERATIONS,", area.module_name()).unwrap();
    }
    out.push_str("];\n");
    out
}

const SAFETY: &str = "    // SAFETY: every pointer is null or valid for its documented use, as the header's contract requires of the caller.\n";

fn area_file(area: Area, operations: &[&Operation]) -> String {
    let mut out = String::from(HEADER);
    writeln!(
        out,
        "\n//! The C functions for operations owned by `{}`.\n",
        area.crate_name()
    )
    .unwrap();
    out.push_str("#![allow(unused_imports)]\n\n");
    out.push_str("use std::ffi::c_char;\nuse std::mem::offset_of;\n\n");
    out.push_str("use verin::*;\n\n");
    out.push_str("use crate::context::Context;\n");
    out.push_str("use crate::operations::{DefaultValue, OperationInfo, ParameterInfo};\n");
    out.push_str("use crate::status::Status;\n");
    out.push_str("use crate::values::{FromValue, IntoValue, optional_expression, optional_from, required, required_from, truth};\n");
    out.push_str("use crate::{calls, raw};\n");

    out.push_str("\n/// The operations' descriptions, for `verin_operation_call` and `verin_declared_operation_*`.\n");
    out.push_str("pub(crate) const OPERATIONS: &[OperationInfo] = &[\n");
    for operation in operations {
        description(&mut out, operation);
    }
    out.push_str("];\n");

    for operation in operations {
        options_definition(&mut out, operation);
        for parameter in operation.parameters {
            choice_helpers(&mut out, operation, parameter);
        }
        function(&mut out, operation, false);
        if operation.lazy != LazyForm::No {
            function(&mut out, operation, true);
        }
    }
    out
}

fn c_string(text: &str) -> String {
    format!("c{text:?}")
}

fn description(out: &mut String, operation: &Operation) {
    writeln!(out, "    OperationInfo {{").unwrap();
    writeln!(out, "        name: {},", c_string(operation.name)).unwrap();
    out.push_str("        parameters: &[\n");
    for parameter in operation.parameters {
        let default = match parameter.default {
            None => "None".to_owned(),
            Some(DefaultValue::Bool(flag)) => format!("Some(DefaultValue::Bool({flag}))"),
            Some(DefaultValue::Integer(integer)) => {
                format!("Some(DefaultValue::Integer({integer}))")
            }
            Some(DefaultValue::Text(text) | DefaultValue::Choice(text)) => {
                format!("Some(DefaultValue::Text({text:?}))")
            }
            Some(DefaultValue::Nothing) => "Some(DefaultValue::Nothing)".to_owned(),
        };
        writeln!(
            out,
            "            ParameterInfo {{ name: {}, kind: {}, default: {default} }},",
            c_string(parameter.name),
            c_string(&shapes::spelling(parameter.kind))
        )
        .unwrap();
    }
    out.push_str("        ],\n");
    writeln!(
        out,
        "        result: {},",
        c_string(&shapes::spelling(operation.result))
    )
    .unwrap();
    out.push_str("    },\n");
}

/// The `#[repr(C)]` field types, in order, for one option.
fn fields(parameter: &Parameter) -> Vec<(String, &'static str)> {
    let name = &names::parameter(parameter.name);
    match shapes::argument(parameter.kind) {
        Argument::Expression { .. } => vec![(name.to_owned(), "u64")],
        Argument::Integer => vec![(name.to_owned(), "i64")],
        Argument::Bool => vec![(name.to_owned(), "bool")],
        Argument::Truth | Argument::Choice { .. } => vec![(name.to_owned(), "i32")],
        Argument::Text { .. } => vec![
            (name.to_owned(), "*const c_char"),
            (format!("{name}_length"), "usize"),
        ],
        Argument::Value { .. } => vec![(name.to_owned(), "*const Value")],
    }
}

fn options_definition(out: &mut String, operation: &Operation) {
    let name = names::options_struct(operation);
    writeln!(
        out,
        "\n/// Options for `{}`. Start from `{}`.",
        operation.name,
        names::options_init(operation)
    )
    .unwrap();
    out.push_str("#[repr(C)]\n");
    writeln!(out, "pub struct {name} {{").unwrap();
    out.push_str("    /// The struct's size, set by the init function.\n    pub size: usize,\n");
    for entry in super::option_layout(operation) {
        let Some(parameter) = entry else {
            out.push_str("    pub budget: *const crate::CallBudget,\n");
            continue;
        };
        writeln!(out, "    /// {}", parameter.documentation).unwrap();
        for (field, kind) in fields(parameter) {
            let field = crate::names::rust_parameter(&field);
            writeln!(out, "    pub {field}: {kind},").unwrap();
        }
    }
    out.push_str("}\n");

    writeln!(out, "\n/// Fills `options` with the declared defaults.\n///\n/// # Safety\n///\n/// `options` is null or valid for one write of `{name}`.").unwrap();
    out.push_str("#[unsafe(no_mangle)]\n");
    writeln!(
        out,
        "pub unsafe extern \"C\" fn {}(options: *mut {name}) {{",
        names::options_init(operation)
    )
    .unwrap();
    writeln!(out, "    let defaults = {name} {{").unwrap();
    writeln!(out, "        size: size_of::<{name}>(),").unwrap();
    for parameter in operation.options() {
        for (field, value) in default_fields(operation, parameter) {
            writeln!(out, "        {field}: {value},").unwrap();
        }
    }
    if operation.has_call_budget() {
        out.push_str("        budget: std::ptr::null(),\n");
    }
    out.push_str("    };\n");
    out.push_str(
        "    // SAFETY: `options` is null or writable, as the header's contract requires.\n",
    );
    out.push_str("    unsafe { raw::clear(options, defaults) }\n}\n");

    // The reader: C options over the declared defaults.
    writeln!(out, "\n/// `{name}` (null for the defaults) as the typed API's options.\n///\n/// # Safety\n///\n/// `options` is null or an initialized `{name}` of at least its `size` bytes.").unwrap();
    writeln!(
        out,
        "unsafe fn {}(ctx: &Ctx<'_>, options: *const {name}) -> Result<{}, Error> {{",
        names::options_reader(operation),
        rust_options(operation)
    )
    .unwrap();
    let options: Vec<&Parameter> = operation.options().collect();
    if options.is_empty() && !operation.has_call_budget() {
        out.push_str("    let _ = (ctx, options);\n");
        writeln!(out, "    Ok({}::default())\n}}", rust_options(operation)).unwrap();
        return;
    }
    writeln!(
        out,
        "    let mut chosen = {}::default();",
        rust_options(operation)
    )
    .unwrap();
    if !options
        .iter()
        .any(|parameter| matches!(shapes::argument(parameter.kind), Argument::Value { .. }))
    {
        out.push_str("    let _ = ctx;\n");
    }
    out.push_str("    // SAFETY: fields are read only within the struct's `size`, as the header's contract requires.\n");
    out.push_str("    unsafe {\n        let size = raw::options_size(options);\n");
    for parameter in options {
        option_reader(out, operation, parameter, &name);
    }
    if operation.has_call_budget() {
        writeln!(out, "        if let Some(budget) = raw::field::<_, *const crate::CallBudget>(options, size, offset_of!({name}, budget)) {{").unwrap();
        out.push_str("            chosen.budget = crate::CallBudget::read(budget)?;\n        }\n");
    }
    out.push_str("    }\n    Ok(chosen)\n}\n");
}

fn default_fields(operation: &Operation, parameter: &Parameter) -> Vec<(String, String)> {
    let default = parameter.default.expect("options have defaults");
    let parameter_name = names::parameter(parameter.name);
    let name = crate::names::rust_parameter(&parameter_name);
    match (shapes::argument(parameter.kind), default) {
        (Argument::Expression { .. }, _) => vec![(name.to_owned(), "0".to_owned())],
        (Argument::Integer, DefaultValue::Integer(value)) => {
            vec![(name.to_owned(), format!("{value}"))]
        }
        (Argument::Bool, DefaultValue::Bool(flag)) => vec![(name.to_owned(), flag.to_string())],
        (Argument::Choice { choices, .. }, DefaultValue::Choice(choice)) => {
            let number = choices
                .iter()
                .position(|c| *c == choice)
                .expect("valid default")
                + 1;
            vec![(name.to_owned(), number.to_string())]
        }
        (Argument::Choice { .. }, _) => vec![(name.to_owned(), "0".to_owned())],
        (Argument::Text { .. }, DefaultValue::Text(text)) => vec![
            (name.to_owned(), format!("{}.as_ptr()", c_string(text))),
            (format!("{name}_length"), text.len().to_string()),
        ],
        (Argument::Text { .. }, _) => vec![
            (name.to_owned(), "std::ptr::null()".to_owned()),
            (format!("{name}_length"), "0".to_owned()),
        ],
        (Argument::Value { .. }, DefaultValue::Nothing) => {
            vec![(name.to_owned(), "std::ptr::null()".to_owned())]
        }
        (shape, default) => unreachable!(
            "`{}`'s option `{name}` ({shape:?}) cannot default to {default:?}; validation should have rejected it",
            operation.name
        ),
    }
}

fn option_reader(out: &mut String, operation: &Operation, parameter: &Parameter, structure: &str) {
    let c_name = names::parameter(parameter.name);
    let name = crate::names::rust_parameter(parameter.name);
    let field = |field: &str, kind: &str| {
        let field = crate::names::rust_parameter(field);
        format!("raw::field::<_, {kind}>(options, size, offset_of!({structure}, {field}))")
    };
    let owned = rust_owned_type(operation, parameter, parameter.kind);
    let value = match shapes::argument(parameter.kind) {
        Argument::Expression { optional: true } => {
            format!(
                "if let Some(bits) = {} {{ chosen.{name} = optional_expression(bits); }}",
                field(&c_name, "u64")
            )
        }
        Argument::Expression { optional: false } => {
            format!(
                "if let Some(bits) = {} {{ chosen.{name} = Expr::from_bits(bits); }}",
                field(&c_name, "u64")
            )
        }
        Argument::Integer => format!(
            "if let Some(value) = {} {{ chosen.{name} = Integer::from_i64(value); }}",
            field(&c_name, "i64")
        ),
        Argument::Bool => format!(
            "if let Some(byte) = {} {{ chosen.{name} = byte != 0; }}",
            field(&c_name, "u8")
        ),
        Argument::Truth => format!(
            "if let Some(number) = {} {{ chosen.{name} = truth(number, {name:?})?; }}",
            field(&c_name, "i32")
        ),
        Argument::Choice { optional, .. } => {
            let reader = names::choice_reader(operation, parameter);
            let convert = if optional {
                format!("{reader}(number, {name:?})?")
            } else {
                format!("required({reader}(number, {name:?})?, {name:?})?")
            };
            format!(
                "if let Some(number) = {} {{ chosen.{name} = {convert}; }}",
                field(&c_name, "i32")
            )
        }
        Argument::Text { optional } => {
            let read = if optional {
                format!("raw::optional_text(text, length, {name:?})?.map(str::to_owned)")
            } else {
                format!("raw::text(text, length, {name:?})?.to_owned()")
            };
            format!(
                "if let (Some(text), Some(length)) = ({}, {}) {{ chosen.{name} = {read}; }}",
                field(&c_name, "*const c_char"),
                field(&format!("{c_name}_length"), "usize")
            )
        }
        Argument::Value { optional } => {
            let convert = if optional {
                format!(
                    "optional_from::<{}>(ctx, raw::object(pointer), {name:?})?",
                    inner_of_option(&owned)
                )
            } else {
                format!("required_from::<{owned}>(ctx, raw::object(pointer), {name:?})?")
            };
            format!(
                "if let Some(pointer) = {} {{ chosen.{name} = {convert}; }}",
                field(&c_name, "*const Value")
            )
        }
    };
    writeln!(out, "        {value}").unwrap();
}

/// `T` for a Rust type spelled `Option<T>`.
fn inner_of_option(owned: &str) -> &str {
    owned
        .strip_prefix("Option<")
        .and_then(|inner| inner.strip_suffix('>'))
        .unwrap_or(owned)
}

fn choice_helpers(out: &mut String, operation: &Operation, parameter: &Parameter) {
    let shape = shapes::argument(parameter.kind);
    let Argument::Choice { choices, .. } = shape else {
        // A choice inside a list or mapping arrives as text in a value.
        if let (Argument::Value { .. }, Some(choices)) = (shape, nested_choices(parameter.kind)) {
            from_value_for_choice(out, operation, parameter, choices);
        }
        return;
    };
    let enumeration = choice_enum(operation, parameter);
    writeln!(
        out,
        "\n/// `{}` as a choice of `{}`'s `{}` (0: absent).",
        names::choice_type(operation, parameter),
        operation.name,
        parameter.name
    )
    .unwrap();
    writeln!(
        out,
        "fn {}(number: i32, parameter: &str) -> Result<Option<{enumeration}>, Error> {{",
        names::choice_reader(operation, parameter)
    )
    .unwrap();
    out.push_str("    match number {\n        0 => Ok(None),\n");
    for (index, choice) in choices.iter().enumerate() {
        writeln!(
            out,
            "        {} => Ok(Some({enumeration}::{})),",
            index + 1,
            camel(choice)
        )
        .unwrap();
    }
    writeln!(
        out,
        "        other => Err(raw::invalid(parameter, format!(\"`{{parameter}}` is {{other}}, not one of the {}_* constants\"))),",
        names::choice_type(operation, parameter).to_ascii_uppercase()
    )
    .unwrap();
    out.push_str("    }\n}\n");
}

fn nested_choices(kind: Type) -> Option<&'static [&'static str]> {
    match kind {
        Type::Choice(choices) => Some(choices),
        Type::List(inner) | Type::Optional(inner) => nested_choices(*inner),
        Type::Mapping(from, to) => nested_choices(*from).or_else(|| nested_choices(*to)),
        _ => None,
    }
}

fn from_value_for_choice(
    out: &mut String,
    operation: &Operation,
    parameter: &Parameter,
    choices: &[&str],
) {
    let enumeration = choice_enum(operation, parameter);
    let listed: Vec<String> = choices.iter().map(|choice| format!("'{choice}'")).collect();
    writeln!(out, "\nimpl FromValue for {enumeration} {{").unwrap();
    out.push_str(
        "    fn from_value(_: &Ctx<'_>, value: &Value, parameter: &str) -> Result<Self, Error> {\n",
    );
    writeln!(
        out,
        "        match value {{\n            Value::Text(text) => {enumeration}::from_name(text).ok_or_else(|| raw::invalid(parameter, format!(\"there is no choice '{{text}}' for `{{parameter}}`; the choices are {}\"))),",
        listed.join(", ")
    )
    .unwrap();
    out.push_str("            _ => Err(raw::invalid(parameter, format!(\"`{parameter}` must be text naming a choice\"))),\n        }\n    }\n}\n");
}

/// The C parameters of a required argument.
pub(super) fn c_arguments(parameter: &Parameter) -> Vec<(String, &'static str)> {
    fields(parameter)
}

/// The Rust statement binding a required argument to its typed value, and
/// how it is passed to the typed API.
fn bind(operation: &Operation, parameter: &Parameter) -> (String, String) {
    let declared = parameter.name;
    let name = &names::parameter(declared);
    let rust = rust_argument_type(operation, parameter);
    let owned = rust_owned_type(operation, parameter, parameter.kind);
    let by_reference = rust.starts_with('&') && rust != "&str";
    let value = match shapes::argument(parameter.kind) {
        Argument::Expression { optional: false } => format!("Expr::from_bits({name})"),
        Argument::Expression { optional: true } => format!("optional_expression({name})"),
        Argument::Integer => format!("Integer::from_i64({name})"),
        Argument::Bool => name.to_owned(),
        Argument::Truth => format!("truth({name}, {declared:?})?"),
        Argument::Text { optional: false } => {
            format!("raw::text({name}, {name}_length, {declared:?})?")
        }
        Argument::Text { optional: true } => {
            format!("raw::optional_text({name}, {name}_length, {declared:?})?.map(str::to_owned)")
        }
        Argument::Choice { optional, .. } => {
            let reader = names::choice_reader(operation, parameter);
            if optional {
                format!("{reader}({name}, {declared:?})?")
            } else {
                format!("required({reader}({name}, {declared:?})?, {declared:?})?")
            }
        }
        Argument::Value { optional: false } => {
            format!("required_from::<{owned}>(ctx, raw::object({name}), {declared:?})?")
        }
        Argument::Value { optional: true } => format!(
            "optional_from::<{}>(ctx, raw::object({name}), {declared:?})?",
            inner_of_option(&owned)
        ),
    };
    let passed = if by_reference {
        format!("&{name}")
    } else {
        name.to_owned()
    };
    (format!("let {name} = {value};"), passed)
}

fn function(out: &mut String, operation: &Operation, lazy: bool) {
    let name = if lazy {
        names::lazy_function(operation)
    } else {
        names::function(operation)
    };
    let output = if lazy {
        Output::Expression {
            optional: false,
            integer: false,
        }
    } else {
        shapes::output(operation.result)
    };
    writeln!(out, "\n/// {}", operation.documentation).unwrap();
    if lazy {
        out.push_str("///\n/// The lazy form: returns a pending value, computed when observed.\n");
    }
    out.push_str("///\n/// # Safety\n///\n/// The header's contract: `ctx` is null or a live context used by this thread only; pointer arguments are null or valid for their documented use.\n");
    out.push_str("#[unsafe(no_mangle)]\n");
    let mut parameters = vec!["ctx: *const Context".to_owned()];
    for parameter in operation.required() {
        for (field, kind) in c_arguments(parameter) {
            parameters.push(format!("{field}: {kind}"));
        }
    }
    parameters.push(format!(
        "options: *const {}",
        names::options_struct(operation)
    ));
    match output {
        Output::Expression { .. } => parameters.push("result: *mut u64".to_owned()),
        Output::Bool => parameters.push("result: *mut bool".to_owned()),
        Output::Truth => parameters.push("result: *mut i32".to_owned()),
        Output::Text => {
            parameters.push("result: *mut *mut c_char".to_owned());
            parameters.push("result_length: *mut usize".to_owned());
        }
        Output::Value => parameters.push("result: *mut *mut Value".to_owned()),
        Output::Nothing => {}
    }
    writeln!(
        out,
        "pub unsafe extern \"C\" fn {name}(\n    {},\n) -> Status {{",
        parameters.join(",\n    ")
    )
    .unwrap();
    out.push_str(SAFETY);
    out.push_str("    unsafe {\n");
    let helper = match output {
        Output::Expression {
            optional: false, ..
        } => "calls::expression(ctx, result, ",
        Output::Expression { optional: true, .. } => "calls::optional_expression(ctx, result, ",
        Output::Bool => "calls::bool(ctx, result, ",
        Output::Truth => "calls::truth(ctx, result, ",
        Output::Text => "calls::text(ctx, result, result_length, ",
        Output::Value => "calls::value(ctx, result, ",
        Output::Nothing => "calls::nothing(ctx, ",
    };
    writeln!(out, "        {helper}|ctx| {{").unwrap();
    let mut passed = Vec::new();
    for parameter in operation.required() {
        let (statement, argument) = bind(operation, parameter);
        writeln!(out, "            {statement}").unwrap();
        passed.push(argument);
    }
    writeln!(
        out,
        "            let options = {}(ctx, options)?;",
        names::options_reader(operation)
    )
    .unwrap();
    passed.push("options".to_owned());
    let call = if lazy {
        format!(
            "ctx.lazy().{}({})",
            identifier(operation),
            passed.join(", ")
        )
    } else {
        format!("ctx.{}({})", identifier(operation), passed.join(", "))
    };
    let body = match output {
        Output::Expression {
            optional: false,
            integer: true,
        } => format!("let value = {call}?;\n            ctx.integer(value)"),
        Output::Expression {
            optional: true,
            integer: true,
        } => format!("{call}?.map(|value| ctx.integer(value)).transpose()"),
        Output::Value => format!("Ok({call}?.into_value())"),
        _ => call,
    };
    writeln!(out, "            {body}").unwrap();
    out.push_str("        })\n    }\n}\n");
}
