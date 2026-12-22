use std::collections::HashSet;
use std::fmt;

use crate::{CallStyle, Certification, Claim, DefaultValue, LazyForm, Operation, Parameter, Type};

/// A rule a declaration breaks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Problem {
    /// The operation's name, as declared.
    pub operation: String,
    pub message: String,
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}`: {}", self.operation, self.message)
    }
}

/// Words that cannot be identifiers in Rust or Python, plus the names the
/// generated code itself uses for parameters.
const RESERVED: &[&str] = &[
    "abstract", "and", "as", "assert", "async", "await", "become", "box", "break", "class",
    "const", "continue", "crate", "def", "del", "do", "dyn", "elif", "else", "enum", "except",
    "extern", "false", "final", "finally", "fn", "for", "from", "gen", "global", "if", "impl",
    "import", "in", "is", "lambda", "let", "loop", "macro", "match", "mod", "move", "mut",
    "nonlocal", "not", "options", "or", "override", "pass", "priv", "pub", "raise", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "unsafe", "unsized", "use", "virtual", "where", "while", "with", "yield",
];

fn reserved(name: &str) -> bool {
    RESERVED.binary_search(&name).is_ok()
}

/// Checks every declaration against the format's rules. An empty result
/// means the declarations are valid.
pub fn validate(operations: &[&Operation]) -> Vec<Problem> {
    let mut problems = Vec::new();
    let mut names = HashSet::with_capacity(operations.len());
    for operation in operations {
        let mut report = |message: String| {
            problems.push(Problem {
                operation: operation.name.to_owned(),
                message,
            });
        };
        if !names.insert(operation.name) {
            report("declared twice".to_owned());
        }
        check_operation(operation, &mut report);
    }
    problems
}

fn check_operation(operation: &Operation, report: &mut impl FnMut(String)) {
    if !operation.name.split('.').all(is_snake_case) {
        report("the name must be snake-case words, optionally with dotted prefixes".to_owned());
    }
    if operation.name.split('.').any(reserved) {
        report("the name is a reserved word in Rust or Python".to_owned());
    }
    check_line("documentation", operation.documentation, report);

    let mut seen_option = false;
    let mut seen_variadic = false;
    for (i, parameter) in operation.parameters.iter().enumerate() {
        if operation.parameters[..i]
            .iter()
            .any(|previous| previous.name == parameter.name)
        {
            report(format!("parameter `{}` is declared twice", parameter.name));
        }
        if parameter.default.is_some() {
            seen_option = true;
        } else if seen_option && !parameter.keyword_only {
            // Python allows a required keyword after an optional parameter.
            // It does not allow a later required positional parameter.
            report(format!(
                "required parameter `{}` comes after an option",
                parameter.name
            ));
        }
        if seen_variadic && !parameter.keyword_only {
            report(format!(
                "`{}` must be keyword-only after Python positional varargs",
                parameter.name
            ));
        }
        if parameter.python_variadic {
            if !matches!(parameter.kind, Type::List(_))
                || parameter.default.is_some()
                || parameter.keyword_only
            {
                report(format!(
                    "Python varargs `{}` must be a required positional list",
                    parameter.name
                ));
            }
            seen_variadic = true;
        }
        check_parameter(parameter, report);
    }

    match operation.style {
        CallStyle::Method
        | CallStyle::NamedMethod { .. }
        | CallStyle::Property
        | CallStyle::Callable
        | CallStyle::Index
        | CallStyle::Protocol { .. } => {
            if operation.style == CallStyle::Index
                && (!matches!(operation.parameters, [_, index] if index.kind == Type::Integer && index.default.is_none() && !index.keyword_only)
                    || operation.lazy != LazyForm::No)
            {
                report("an eager index takes the receiver and one required integer".to_owned());
            }
            if operation.style == CallStyle::Property && operation.parameters.len() != 1 {
                report("a property takes only the receiver".to_owned());
            }
            if let CallStyle::NamedMethod { python } = operation.style
                && (!python.is_ascii() || !is_snake_case(python) || reserved(python))
            {
                report("the Python method name must be a Python identifier".to_owned());
            }
            let receiver = operation.parameters.first();
            if !receiver.is_some_and(|first| first.default.is_none() && first.kind.is_expression())
            {
                report("a method's first parameter must be a required expression".to_owned());
            }
        }
        CallStyle::Static { on } => {
            if !on.is_expression() && on != Type::Scaling {
                report("static methods live on an expression class".to_owned());
            }
        }
        CallStyle::Constructor { on } => {
            let scaling_factory = on == Type::Scaling && operation.result == Type::AffineTransform;
            if !scaling_factory && (!on.is_expression() || operation.result != on) {
                report("a constructor must return an instance of its class".to_owned());
            }
        }
        CallStyle::MathFunction => {
            if operation.parameters.is_empty()
                || !operation.parameters.iter().all(|parameter| {
                    matches!(
                        (parameter.kind, parameter.default),
                        (Type::Expression, None)
                            | (Type::List(Type::Expression), None)
                            | (
                                Type::Optional(Type::Expression),
                                Some(DefaultValue::Nothing)
                            )
                    ) || (parameter.keyword_only
                        && parameter.kind == Type::Bool
                        && parameter.default.is_none())
                })
                || operation.result != Type::Expression
            {
                report(
                    "a mathematical function takes scalar expressions or lists of them, plus any required boolean convention keywords, and returns an expression"
                        .to_owned(),
                );
            }
        }
        CallStyle::Constant { python } | CallStyle::ClassConstant { python, .. } => {
            let result_allowed = match operation.style {
                CallStyle::ClassConstant { on, .. } => on.is_expression() && operation.result == on,
                _ => matches!(operation.result, Type::Expression | Type::NamedConstant),
            };
            if !operation.parameters.is_empty() || !result_allowed || operation.lazy != LazyForm::No
            {
                report("a constant is an eager nullary expression constructor".to_owned());
            }
            if !python.is_ascii()
                || !is_snake_case(&python.to_ascii_lowercase())
                || reserved(python)
            {
                report("the Python constant name must be a Python identifier".to_owned());
            }
        }
        CallStyle::NamedFunction { python } => {
            if !python.is_ascii()
                || !is_snake_case(&python.to_ascii_lowercase())
                || RESERVED.contains(&python)
            {
                report("the Python function name must be a Python identifier".to_owned());
            }
        }
        CallStyle::Function => {}
    }

    check_type(operation.result, true, &mut |message| {
        report(format!("result: {message}"))
    });
    if operation.lazy != LazyForm::No && !operation.result.is_expression() {
        report("only operations that return an expression have a lazy form".to_owned());
    }
    if operation.cacheable && operation.result == Type::Nothing {
        report("an operation that returns nothing has no result to cache".to_owned());
    }

    match operation.claim {
        Claim::Kind { kind, statement } => {
            check_name("claim kind", kind, report);
            check_line("claim statement", statement, report);
        }
        Claim::None { reason } => {
            check_line("the reason for no claim", reason, report);
            if !matches!(operation.certificate, Certification::None { .. }) {
                report("an operation without a claim has nothing to certify".to_owned());
            }
        }
    }
    match operation.certificate {
        Certification::Kind { kind, checker } => {
            check_name("certificate kind", kind, report);
            check_name("checker", checker, report);
        }
        Certification::None { reason } => {
            check_line("the reason for no certificate", reason, report)
        }
    }
}

fn check_parameter(parameter: &Parameter, report: &mut impl FnMut(String)) {
    let name = parameter.name;
    if !is_snake_case(name) {
        report(format!("parameter `{name}` must be snake-case words"));
    }
    // `where` is an approved keyword in Python and C; Rust uses `r#where`.
    if reserved(name) && name != "where" {
        report(format!(
            "parameter `{name}` is a reserved word in Rust or Python"
        ));
    }
    if let Some(problem) = line_problem(parameter.documentation) {
        report(format!("parameter `{name}`'s documentation {problem}"));
    }
    check_type(parameter.kind, false, &mut |message| {
        report(format!("parameter `{name}`: {message}"))
    });
    if let Some(default) = parameter.default {
        if !parameter.kind.accepts(default) {
            report(format!(
                "parameter `{name}`: the default {default:?} does not fit {:?}",
                parameter.kind
            ));
        }
        if let DefaultValue::Text(text) = default
            && text.contains(['"', '\\', '\n'])
        {
            report(format!(
                "parameter `{name}`: a default text cannot contain quotes, backslashes, or newlines"
            ));
        }
    }
}

fn check_type(kind: Type, is_result: bool, report: &mut impl FnMut(String)) {
    match kind {
        Type::Report | Type::IncompletePart if !is_result => {
            report("a record is only a result type".to_owned())
        }
        Type::RewriteMethod if is_result => {
            report("a rewrite method is only a parameter type".to_owned())
        }
        Type::Cost if is_result => report("a cost is only a parameter type".to_owned()),
        Type::Budget if is_result => report("a budget is only a parameter type".to_owned()),
        Type::DecimalLiteral | Type::FloatInput if is_result => {
            report("a literal input is only a parameter type".to_owned())
        }
        Type::RingNames | Type::RingValues | Type::MatrixInput if is_result => {
            report("input alternatives are only supported as parameters".to_owned());
        }
        Type::UnitTarget if is_result => {
            report("a unit target is only a parameter type".to_owned())
        }
        Type::Nothing if !is_result => report("`Nothing` is only a result type".to_owned()),
        Type::List(inner) => match inner {
            Type::Nothing | Type::Optional(_) => {
                report(format!("a list of {inner:?} is not allowed"))
            }
            inner => check_type(*inner, is_result, report),
        },
        Type::Optional(inner) => match inner {
            Type::Nothing | Type::Optional(_) => {
                report(format!("an optional {inner:?} is not allowed"))
            }
            inner => check_type(*inner, is_result, report),
        },
        Type::Mapping(_, _) if is_result => report("a mapping is only a parameter type".to_owned()),
        Type::Mapping(from, to) => {
            for inner in [from, to] {
                match inner {
                    Type::Nothing | Type::Optional(_) | Type::Mapping(_, _) => {
                        report(format!("a mapping of {inner:?} is not allowed"))
                    }
                    inner => check_type(*inner, is_result, report),
                }
            }
        }
        Type::Choice(choices) => {
            if choices.is_empty() {
                report("a choice needs at least one name".to_owned());
            }
            for (i, choice) in choices.iter().enumerate() {
                if !is_snake_case(choice) {
                    report(format!("choice `{choice}` must be snake-case words"));
                }
                if choices[..i].contains(choice) {
                    report(format!("choice `{choice}` is listed twice"));
                }
            }
        }
        _ => {}
    }
}

fn check_name(what: &str, name: &str, report: &mut impl FnMut(String)) {
    if !is_snake_case(name) {
        report(format!("the {what} `{name}` must be snake-case words"));
    }
}

/// Documentation and reasons: one non-empty line ending with a period.
fn check_line(what: &str, text: &str, report: &mut impl FnMut(String)) {
    if let Some(problem) = line_problem(text) {
        report(format!("{what} {problem}"));
    }
}

fn line_problem(text: &str) -> Option<&'static str> {
    if text.trim().is_empty() {
        Some("is empty")
    } else if text.contains('\n') {
        Some("must be one line")
    } else if !text.ends_with('.') {
        Some("must end with a period")
    } else {
        None
    }
}

fn is_snake_case(name: &str) -> bool {
    !name.is_empty()
        && name.split('_').all(|word| {
            word.starts_with(|c: char| c.is_ascii_lowercase())
                && word
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
        })
}
