//! The text being parsed, and errors that point into it.

use cedar_kernel::{Error, ErrorKind};

pub(crate) struct Source {
    pub(crate) chars: Vec<char>,
}

impl Source {
    pub(crate) fn new(text: &str) -> Source {
        Source {
            chars: text.chars().collect(),
        }
    }

    /// A syntax error at characters `start..end`: the message, the column,
    /// and the text with a marker under the place.
    pub(crate) fn error(&self, start: usize, end: usize, message: &str) -> Error {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: "text".into(),
            },
            self.message(start, end, message),
        )
    }

    pub(crate) fn message(&self, start: usize, end: usize, message: &str) -> String {
        let mut text = format!("{message} (column {})\n    ", start + 1);
        text.extend(self.chars.iter().map(|&c| if c == '\n' { ' ' } else { c }));
        text.push_str("\n    ");
        text.extend(std::iter::repeat_n(' ', start));
        text.extend(std::iter::repeat_n('^', end.saturating_sub(start).max(1)));
        text
    }
}
