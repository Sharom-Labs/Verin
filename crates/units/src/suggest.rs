//! Closest valid names for a misspelled one (exact strings never guess).
//!
//! Candidates are a stem with its allowed prefixes (`m` with `k`, `μ`,
//! ...). Distances are computed on reversed strings, so a stem's rows are
//! computed once and each prefix only extends them. A stem that is too
//! many edits away whatever prefix follows is dropped with all of them:
//! each further character covers at most one more target character.

/// The largest edit distance that still counts as a misspelling of a name
/// this long: one edit up to three characters (almost every short unit is
/// two edits from any short name), two beyond.
fn most(length: usize) -> usize {
    if length <= 3 { 1 } else { 2 }
}

/// The longest prefix (`da`), in characters.
const LONGEST_PREFIX: usize = 2;

/// Up to three candidates within one or two edits of `name` (by its
/// length), closest first. A
/// difference only in ASCII case costs nothing, so `Kg` finds `kg` first.
pub(crate) fn closest<'a, P>(name: &str, stems: impl Iterator<Item = (&'a str, P)>) -> Vec<String>
where
    P: Iterator<Item = &'a str>,
{
    let target: Vec<char> = name.chars().rev().collect();
    let most = most(target.len());
    let mut table = Table::new(target.len());
    let mut stem_row = Vec::with_capacity(target.len() + 1);
    let mut scored: Vec<(usize, &'a str, &'a str)> = Vec::new();
    for (stem, prefixes) in stems {
        table.start();
        for c in stem.chars().rev() {
            table.extend(c, &target);
        }
        if table.at_least_after(LONGEST_PREFIX) > most {
            continue;
        }
        stem_row.clone_from(&table.row);
        for prefix in prefixes {
            table.row.clone_from(&stem_row);
            for c in prefix.chars().rev() {
                table.extend(c, &target);
            }
            let distance = table.row[target.len()];
            if distance <= most {
                scored.push((distance, prefix, stem));
            }
        }
    }
    fn spelled<'s>(
        (_, prefix, stem): &(usize, &'s str, &'s str),
    ) -> std::iter::Chain<std::str::Chars<'s>, std::str::Chars<'s>> {
        prefix.chars().chain(stem.chars())
    }
    scored.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| spelled(a).cmp(spelled(b))));
    scored.dedup_by(|a, b| spelled(a).eq(spelled(b)));
    scored
        .into_iter()
        .take(3)
        .map(|(_, prefix, stem)| format!("{prefix}{stem}"))
        .collect()
}

/// The last row of the edit-distance table, and a scratch row.
struct Table {
    row: Vec<usize>,
    next: Vec<usize>,
    length: usize,
}

impl Table {
    fn new(target_length: usize) -> Table {
        Table {
            row: Vec::with_capacity(target_length + 1),
            next: vec![0; target_length + 1],
            length: 0,
        }
    }

    /// The row of the empty candidate.
    fn start(&mut self) {
        self.row.clear();
        self.row.extend(0..self.next.len());
        self.length = 0;
    }

    /// Appends one candidate character.
    fn extend(&mut self, c: char, target: &[char]) {
        self.length += 1;
        self.next[0] = self.length;
        for (j, t) in target.iter().enumerate() {
            let substitution = self.row[j] + usize::from(!c.eq_ignore_ascii_case(t));
            self.next[j + 1] = substitution.min(self.row[j + 1] + 1).min(self.next[j] + 1);
        }
        std::mem::swap(&mut self.row, &mut self.next);
    }

    /// A lower bound on the final distance once at most `more` characters
    /// are appended: reaching column `j` costs `row[j]`, and the target's
    /// remaining characters beyond `more` must each be inserted.
    fn at_least_after(&self, more: usize) -> usize {
        let last = self.row.len() - 1;
        self.row
            .iter()
            .enumerate()
            .map(|(j, &cost)| cost + (last - j).saturating_sub(more))
            .min()
            .unwrap_or(0)
    }
}
