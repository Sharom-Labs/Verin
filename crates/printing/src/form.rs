use verin_kernel::{Error, ErrorKind, Value};

/// The forms `to_text` writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    /// Readable one-line Unicode, such as `x² + π·√2 + 1/2` (`str`).
    OneLine,
    /// The 2-D Unicode layout.
    Pretty,
    /// LaTeX source.
    Latex,
    /// Exact, readable Python (`repr`).
    Code,
    /// The same 2-D layout with ASCII glyphs.
    PrettyAscii,
}

/// The names `to_text` accepts for `form`, in declaration order.
const NAMES: [(&str, Form); 4] = [
    ("pretty", Form::Pretty),
    ("latex", Form::Latex),
    ("code", Form::Code),
    ("pretty_ascii", Form::PrettyAscii),
];

impl Form {
    /// Reads the `form` argument: nothing means the one-line form; any other
    /// text must be an exact name.
    pub fn from_value(value: &Value) -> Result<Form, Error> {
        match value {
            Value::Nothing => Ok(Form::OneLine),
            Value::Text(name) => NAMES
                .iter()
                .find(|(candidate, _)| candidate == name)
                .map(|(_, form)| *form)
                .ok_or_else(|| unknown(name)),
            other => Err(Error::new(
                ErrorKind::InvalidArgument {
                    parameter: "form".into(),
                },
                format!("form must be text such as 'latex', not {other:?}"),
            )),
        }
    }
}

fn unknown(name: &str) -> Error {
    let lower = name.to_lowercase();
    let close: Vec<&str> = NAMES
        .iter()
        .map(|(candidate, _)| *candidate)
        .filter(|candidate| {
            lower == *candidate
                || lower.starts_with(&candidate[..2])
                || candidate.contains(lower.as_str())
        })
        .collect();
    let hint = match close.as_slice() {
        [only] => format!("did you mean '{only}'?"),
        _ => {
            "the forms are 'pretty', 'pretty_ascii', 'latex', and 'code', or none for the one-line form".to_string()
        }
    };
    Error::new(
        ErrorKind::InvalidArgument {
            parameter: "form".into(),
        },
        format!("there is no form named '{name}'; {hint}"),
    )
}
