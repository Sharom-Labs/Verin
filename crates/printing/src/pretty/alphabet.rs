//! Choose glyphs before measuring rows, so a spelling such as `alpha`
//! takes its full width in a fraction, fence, or matrix column.

use std::fmt::Write as _;

use super::layout::Layout;

#[derive(Clone, Copy)]
pub(super) enum Alphabet {
    Unicode,
    Ascii,
}

impl Alphabet {
    pub(super) fn choose<T>(self, unicode: T, ascii: T) -> T {
        match self {
            Self::Unicode => unicode,
            Self::Ascii => ascii,
        }
    }

    pub(super) fn text(self, text: impl Into<String>) -> Layout {
        let text = text.into();
        if matches!(self, Self::Ascii) && !text.is_ascii() {
            return Layout::text(ascii_text(&text));
        }
        Layout::text(text)
    }

    pub(super) fn prefix(self, text: &str, value: Layout) -> Layout {
        Layout::line([self.text(text), value])
    }
}

fn ascii_text(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut script = None;
    for c in text.chars() {
        let script_letter = (!c.is_ascii())
            .then(|| {
                (b' '..=b'~').map(char::from).find_map(|a| {
                    if crate::names::subscript(a) == Some(c) {
                        Some(('_', a))
                    } else if crate::names::superscript(a) == Some(c) {
                        Some(('^', a))
                    } else {
                        None
                    }
                })
            })
            .flatten();
        if let Some((mark, letter)) = script_letter {
            if script != Some(mark) {
                out.push(mark);
            }
            out.push(letter);
            script = Some(mark);
            continue;
        }
        script = None;
        if c.is_ascii() {
            out.push(c);
            continue;
        }
        let token = match c {
            '·' | '×' => "*",
            '−' => "-",
            '≠' => "!=",
            '≤' => "<=",
            '≥' => ">=",
            '∈' => "in",
            '∧' => "and",
            '∨' => "or",
            '¬' => "not ",
            '⇒' => "=>",
            '↦' => "|->",
            '→' => "->",
            '∀' => "forall ",
            '∃' => "exists ",
            '∪' => " union ",
            '∩' => " intersect ",
            '√' => "sqrt ",
            '∑' => "sum",
            '∏' => "prod",
            '∫' => "int",
            '∂' => "d",
            '∞' => "infinity",
            'ⅈ' => "I",
            'ℯ' => "E",
            'ℝ' => "Reals",
            'ℂ' => "Complexes",
            'ℚ' => "Rationals",
            'ℤ' => "Integers",
            'ℕ' => "Naturals",
            '′' => "'",
            '″' => "''",
            '‴' => "'''",
            '…' => "...",
            _ => match crate::names::greek_name(c) {
                Some(name) => name,
                None => {
                    write!(out, "\\u{{{:x}}}", u32::from(c)).unwrap();
                    continue;
                }
            },
        };
        out.push_str(token);
    }
    out
}
