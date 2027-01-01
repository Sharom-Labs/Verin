//! `Decorations(...)` (a small Python class) to the kernel's decorations.
//! Mark names come from a fixed list; a misspelling raises with a
//! suggestion.

use pyo3::prelude::*;
use pyo3::types::PyString;
use verin::{Decorations, Error, ErrorKind, Mark};

use crate::errors;

const OVER: &[(&str, Mark)] = &[
    ("hat", Mark::Hat),
    ("bar", Mark::Bar),
    ("tilde", Mark::Tilde),
    ("dot", Mark::Dot),
    ("double_dot", Mark::DoubleDot),
    ("arrow", Mark::Arrow),
    ("check", Mark::Check),
    ("breve", Mark::Breve),
    ("ring", Mark::Ring),
];

const UNDER: &[(&str, Mark)] = &[
    ("line", Mark::Line),
    ("tilde", Mark::Tilde),
    ("dot", Mark::Dot),
];

pub(crate) fn from_python(object: &Bound<'_, PyAny>) -> PyResult<Decorations> {
    let py = object.py();
    let text = |field: &str| -> PyResult<Option<String>> {
        let value = object.getattr(field)?;
        if value.is_none() {
            Ok(None)
        } else {
            Ok(Some(value.extract()?))
        }
    };
    Ok(Decorations {
        over: marks(py, &object.getattr("over")?, "over", OVER)?,
        under: marks(py, &object.getattr("under")?, "under", UNDER)?,
        left_superscript: text("left_superscript")?,
        left_subscript: text("left_subscript")?,
        primes: object.getattr("primes")?.extract()?,
    })
}

/// One mark name or a sequence of them, stacked from the symbol outward.
fn marks(
    py: Python<'_>,
    value: &Bound<'_, PyAny>,
    field: &str,
    table: &[(&str, Mark)],
) -> PyResult<Vec<Mark>> {
    if value.is_none() {
        return Ok(Vec::new());
    }
    let names: Vec<String> = if value.is_instance_of::<PyString>() {
        vec![value.extract()?]
    } else {
        value.extract()?
    };
    names
        .iter()
        .map(|name| {
            table
                .iter()
                .find(|(known, _)| known == name)
                .map(|(_, mark)| *mark)
                .ok_or_else(|| unknown_mark(py, field, name, table))
        })
        .collect()
}

fn unknown_mark(py: Python<'_>, field: &str, name: &str, table: &[(&str, Mark)]) -> PyErr {
    let known: Vec<&str> = table.iter().map(|(known, _)| *known).collect();
    let start: String = name.chars().take(2).collect();
    let suggestions: Vec<String> = known
        .iter()
        .filter(|known| known.starts_with(&start))
        .map(|known| known.to_string())
        .collect();
    let hint = match suggestions.as_slice() {
        [only] => format!("did you mean '{only}'? "),
        _ => String::new(),
    };
    errors::to_python(
        py,
        Error::new(
            ErrorKind::UnknownName {
                name: name.to_string(),
                suggestions,
            },
            format!(
                "there is no {field}= mark named '{name}'; {hint}the marks are {}",
                known.join(", ")
            ),
        ),
    )
}
