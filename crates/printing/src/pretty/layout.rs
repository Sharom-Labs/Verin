//! Terminal cells and a baseline, not byte or scalar offsets. Keep trailing
//! padding internally for composition, but omit it at the output boundary.

use unicode_width::UnicodeWidthStr;

use super::alphabet::Alphabet;

pub(super) struct Layout {
    rows: Vec<String>,
    width: usize,
    baseline: usize,
    // A single unpadded row of glyphs whose widths add across joins.
    simple: bool,
}

impl Layout {
    pub(super) fn text(text: impl Into<String>) -> Self {
        let mut text = text.into();
        let needs_escaping = |c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}');
        if text.chars().any(needs_escaping) {
            let mut escaped = String::with_capacity(text.len());
            for c in text.chars() {
                if needs_escaping(c) {
                    escaped.extend(c.escape_default());
                } else {
                    escaped.push(c);
                }
            }
            text = escaped;
        }
        let simple = text.chars().all(|c| {
            c.is_ascii() || matches!(c, '·' | '×' | '↦' | '⇒' | '∧' | '∨' | '≤' | '≥' | '≠')
        });
        let mut layout = Self::rows(vec![text], 0);
        layout.simple = simple;
        layout
    }

    fn rows(rows: Vec<String>, baseline: usize) -> Self {
        let width = rows.iter().map(|row| row.width()).max().unwrap_or(0);
        Self {
            simple: false,
            rows,
            width,
            baseline,
        }
    }

    pub(super) fn line(parts: impl IntoIterator<Item = Self>) -> Self {
        let parts: Vec<_> = parts.into_iter().collect();
        // Do not run Unicode width analysis over the whole inner expression
        // again at each enclosing call. Other strings may contain joiners.
        if parts.iter().all(|p| p.simple) {
            let mut row = String::with_capacity(parts.iter().map(|p| p.rows[0].len()).sum());
            let mut width = 0;
            for part in parts {
                width += part.width;
                row.push_str(&part.rows[0]);
            }
            return Self {
                rows: vec![row],
                width,
                baseline: 0,
                simple: true,
            };
        }
        let above = parts.iter().map(|p| p.baseline).max().unwrap_or(0);
        let below = parts
            .iter()
            .map(|p| p.rows.len() - p.baseline)
            .max()
            .unwrap_or(1);
        let width: usize = parts.iter().map(|p| p.width).sum();
        let mut rows = vec![String::new(); above + below];
        for part in parts {
            let top = above - part.baseline;
            for (i, row) in rows.iter_mut().enumerate() {
                let source = i.checked_sub(top).and_then(|i| part.rows.get(i));
                let used = source.map_or(0, |source| {
                    row.push_str(source);
                    source.width()
                });
                spaces(row, part.width.saturating_sub(used));
            }
        }
        // A user name can contain a Unicode variation selector or joiner.
        // Measure the joined result too, not just its component widths.
        let mut joined = Self::rows(rows, above);
        joined.width = joined.width.max(width);
        joined
    }

    pub(super) fn fraction(alphabet: Alphabet, top: Self, bottom: Self) -> Self {
        let bar = Self::text(
            alphabet
                .choose("─", "-")
                .repeat(top.width.max(bottom.width)),
        );
        Self::stack(vec![top, bar, bottom], 1)
    }

    pub(super) fn tower(bases: Vec<Self>, top: Self) -> Self {
        let width = top.width + bases.iter().map(|base| base.width).sum::<usize>();
        let below = bases[0].rows.len() - bases[0].baseline;
        let mut rows = Vec::new();
        let mut indent = width;
        for part in std::iter::once(top).chain(bases.into_iter().rev()) {
            indent -= part.width;
            let padding = " ".repeat(indent);
            rows.extend(part.rows.into_iter().map(|row| format!("{padding}{row}")));
        }
        Self {
            baseline: rows.len() - below,
            rows,
            width,
            simple: false,
        }
    }

    pub(super) fn power(base: Self, exponent: Self) -> Self {
        let height = exponent.rows.len() + base.rows.len();
        let baseline = exponent.rows.len() + base.baseline;
        let width = base.width + exponent.width;
        let mut rows = Vec::with_capacity(height);
        for exponent in exponent.rows {
            rows.push(format!("{}{exponent}", " ".repeat(base.width)));
        }
        rows.extend(base.rows);
        Self {
            simple: false,
            rows,
            width,
            baseline,
        }
    }

    pub(super) fn radical(alphabet: Alphabet, radicand: Self, index: &str) -> Self {
        let height = radicand.rows.len();
        let roof = Self::text(alphabet.choose("─", "-").repeat(radicand.width));
        let inside = Self::stack(vec![roof, radicand], 1);
        let mut edge = vec![" "; height + 1];
        edge[0] = alphabet.choose("┌", "+");
        edge[1..height].fill(alphabet.choose("│", "|"));
        edge[height] = alphabet.choose("√", "\\");
        let edge = Self::rows(
            edge.into_iter().map(str::to_owned).collect(),
            inside.baseline,
        );
        let index = Self::rows(vec![index.to_owned(), String::new()], 1);
        Self::line([index, edge, inside])
    }

    pub(super) fn stack(parts: Vec<Self>, anchor: usize) -> Self {
        let width = parts.iter().map(|p| p.width).max().unwrap_or(0);
        let mut rows = Vec::new();
        let mut baseline = 0;
        for (i, part) in parts.into_iter().enumerate() {
            if i == anchor {
                baseline = rows.len() + part.baseline;
            }
            let prefix = " ".repeat((width - part.width) / 2);
            rows.extend(part.rows.into_iter().map(|row| format!("{prefix}{row}")));
        }
        Self {
            simple: false,
            rows,
            width,
            baseline,
        }
    }

    pub(super) fn grid(cells: Vec<Vec<Self>>) -> Self {
        let mut widths = vec![0; cells[0].len()];
        for row in &cells {
            for (width, cell) in widths.iter_mut().zip(row) {
                *width = (*width).max(cell.width);
            }
        }
        let rows = cells
            .into_iter()
            .map(|row| {
                Self::line(row.into_iter().zip(&widths).enumerate().flat_map(
                    |(column, (mut cell, width))| {
                        let gap = Self::text(if column == 0 { "" } else { "  " });
                        let left = Self::text(" ".repeat((width - cell.width) / 2));
                        cell.simple = false;
                        cell.width = width - left.width;
                        [gap, left, cell]
                    },
                ))
            })
            .collect::<Vec<_>>();
        let anchor = rows.len() / 2;
        Self::stack(rows, anchor)
    }

    pub(super) fn fenced(self, left: [&str; 4], right: [&str; 4]) -> Self {
        let side = |pieces: [&str; 4]| {
            let height = self.rows.len();
            if height == 1 {
                return Self::text(pieces[0]);
            }
            let mut rows = vec![pieces[2].to_owned(); height];
            rows[0] = pieces[1].to_owned();
            rows[height - 1] = pieces[3].to_owned();
            Self::rows(rows, self.baseline)
        };
        let (left, right) = (side(left), side(right));
        Self::line([left, self, right])
    }

    pub(super) fn left_brace(self, alphabet: Alphabet) -> Self {
        let height = self.rows.len();
        if height == 1 {
            return Self::line([Self::text("{ "), self]);
        }
        let mut rows = vec![alphabet.choose("⎪ ", "| ").to_owned(); height];
        rows[0] = alphabet.choose("⎧ ", "/ ").into();
        rows[height - 1] = alphabet.choose("⎩ ", "\\ ").into();
        if height > 2 {
            rows[height / 2] = alphabet.choose("⎨ ", "{ ").into();
        }
        Self::line([Self::rows(rows, self.baseline), self])
    }

    pub(super) fn parens(self, alphabet: Alphabet) -> Self {
        self.fenced(
            alphabet.choose(["(", "⎛", "⎜", "⎝"], ["(", "/", "|", "\\"]),
            alphabet.choose([")", "⎞", "⎟", "⎠"], [")", "\\", "|", "/"]),
        )
    }

    pub(super) fn write(self, out: &mut String) {
        for (index, row) in self.rows.iter().enumerate() {
            if index != 0 {
                out.push('\n');
            }
            out.push_str(row.trim_end_matches(' '));
        }
    }
}

fn spaces(row: &mut String, count: usize) {
    row.extend(std::iter::repeat_n(' ', count));
}
