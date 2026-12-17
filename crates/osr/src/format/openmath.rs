//! OpenMath 2.0 JSON (2019 revision, §3.3) restricted to the OSR v1
//! fragment (V1-E-002): anything else is rejected (V1-C-001).

use serde_json::Value;

use super::FormatError;
use super::json::{Object, integer, is_variable_name};
use crate::term::{Symbol, Term};

/// Reads one expression of the fragment.
pub fn read_term(value: &Value, path: &str) -> Result<Term, FormatError> {
    let kind = value
        .get("kind")
        .and_then(Value::as_str)
        .ok_or_else(|| FormatError::at(path, "an OpenMath object with a \"kind\" is expected"))?;
    match kind {
        "OMS" => read_symbol(value, path).map(Term::Symbol),
        "OMV" => read_variable(value, path).map(Term::Variable),
        "OMI" => {
            let object = Object::new(value, path, &["kind", "integer"], &[])?;
            integer(object.value("integer")?, &object.place("integer")).map(Term::Integer)
        }
        "OMA" => {
            let object = Object::new(value, path, &["kind", "applicant", "arguments"], &[])?;
            let arguments = object.array("arguments")?;
            if arguments.is_empty() {
                return Err(FormatError::at(path, "an OMA needs at least one argument"));
            }
            let arguments = arguments
                .iter()
                .enumerate()
                .map(|(i, a)| read_term(a, &format!("{}[{i}]", object.place("arguments"))))
                .collect::<Result<Vec<_>, _>>()?;
            let applicant = object.value("applicant")?;
            let applicant_path = object.place("applicant");
            match applicant.get("kind").and_then(Value::as_str) {
                Some("OMS") => Ok(Term::Apply(
                    read_symbol(applicant, &applicant_path)?,
                    arguments,
                )),
                Some("OMA") => {
                    let function = read_term(applicant, &applicant_path)?;
                    if !is_integral_of_lambda(&function) {
                        return Err(FormatError::at(
                            &applicant_path,
                            "the only applicant other than a symbol is calculus1#int of a lambda (V1-E-002b)",
                        ));
                    }
                    let [argument] = <[Term; 1]>::try_from(arguments).map_err(|_| {
                        FormatError::at(path, "a residual integral takes exactly one argument")
                    })?;
                    Ok(Term::Residual {
                        function: Box::new(function),
                        argument: Box::new(argument),
                    })
                }
                _ => Err(FormatError::at(
                    &applicant_path,
                    "an OMA applicant must be a symbol (V1-E-002)",
                )),
            }
        }
        "OMBIND" => {
            let object = Object::new(value, path, &["kind", "binder", "variables", "object"], &[])?;
            let binder = read_symbol(object.value("binder")?, &object.place("binder"))?;
            let variables = object.array("variables")?;
            if variables.is_empty() {
                return Err(FormatError::at(
                    path,
                    "an OMBIND binds at least one variable",
                ));
            }
            let variables = variables
                .iter()
                .enumerate()
                .map(|(i, v)| read_variable(v, &format!("{}[{i}]", object.place("variables"))))
                .collect::<Result<Vec<_>, _>>()?;
            let body = read_term(object.value("object")?, &object.place("object"))?;
            Ok(Term::Bind(binder, variables, Box::new(body)))
        }
        other => Err(FormatError::at(
            path,
            format!("{other:?} is outside the OSR v1 fragment (V1-E-002)"),
        )),
    }
}

/// `calculus1#int` applied to one `fns1#lambda` binding.
pub(crate) fn is_integral_of_lambda(term: &Term) -> bool {
    matches!(
        term,
        Term::Apply(head, arguments)
            if head.is("calculus1", "int")
                && matches!(arguments.as_slice(), [Term::Bind(binder, _, _)] if binder.is("fns1", "lambda"))
    )
}

fn read_symbol(value: &Value, path: &str) -> Result<Symbol, FormatError> {
    let object = Object::new(value, path, &["kind", "cd", "name"], &[])?;
    object.constant("kind", "OMS")?;
    Ok(Symbol::new(object.string("cd")?, object.string("name")?))
}

fn read_variable(value: &Value, path: &str) -> Result<String, FormatError> {
    let object = Object::new(value, path, &["kind", "name"], &[])?;
    object.constant("kind", "OMV")?;
    let name = object.string("name")?;
    if !is_variable_name(name) {
        return Err(FormatError::at(
            &object.place("name"),
            format!("{name:?} is not a variable name"),
        ));
    }
    Ok(name.into())
}

/// Writes `term` in the OpenMath JSON encoding (the inverse of
/// [`read_term`]).
pub fn write_term(term: &Term) -> Value {
    use serde_json::json;
    let symbol = |s: &Symbol| json!({"kind": "OMS", "cd": s.cd, "name": s.name});
    let variable = |name: &str| json!({"kind": "OMV", "name": name});
    match term {
        Term::Symbol(s) => symbol(s),
        Term::Variable(name) => variable(name),
        Term::Integer(value) => json!({"kind": "OMI", "integer": value}),
        Term::Apply(head, arguments) => json!({
            "kind": "OMA",
            "applicant": symbol(head),
            "arguments": arguments.iter().map(write_term).collect::<Vec<_>>(),
        }),
        Term::Bind(binder, bound, body) => json!({
            "kind": "OMBIND",
            "binder": symbol(binder),
            "variables": bound.iter().map(|v| variable(v)).collect::<Vec<_>>(),
            "object": write_term(body),
        }),
        Term::Residual { function, argument } => json!({
            "kind": "OMA",
            "applicant": write_term(function),
            "arguments": [write_term(argument)],
        }),
    }
}
