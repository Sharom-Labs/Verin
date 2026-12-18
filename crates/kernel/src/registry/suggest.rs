/// At most this many suggestions are offered.
const MAXIMUM_SUGGESTIONS: usize = 5;

/// Exact names close to `name`, closest first, for "did you mean" messages.
///
/// Closeness is the edit distance between lowercased names; a candidate
/// qualifies within a third of the name's length (at least one edit).
pub(crate) fn suggestions<'a>(
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Vec<String> {
    let wanted: Vec<char> = name.to_lowercase().chars().collect();
    let limit = (wanted.len() / 3).max(1);
    let mut other = Vec::new();
    let mut row = Vec::new();
    let mut close: Vec<(usize, &str)> = candidates
        .filter_map(|candidate| {
            other.clear();
            other.extend(candidate.to_lowercase().chars());
            if wanted.len().abs_diff(other.len()) > limit {
                return None;
            }
            let distance = edit_distance(&wanted, &other, &mut row);
            (distance <= limit).then_some((distance, candidate))
        })
        .collect();
    close.sort();
    close
        .into_iter()
        .take(MAXIMUM_SUGGESTIONS)
        .map(|(_, candidate)| candidate.to_string())
        .collect()
}

/// Levenshtein distance: insertions, deletions, and substitutions.
fn edit_distance(a: &[char], b: &[char], row: &mut Vec<usize>) -> usize {
    row.clear();
    row.extend(0..=b.len());
    for (i, &ca) in a.iter().enumerate() {
        let mut diagonal = row[0];
        row[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let above = row[j + 1];
            let substitution = diagonal + usize::from(ca != cb);
            row[j + 1] = substitution.min(above + 1).min(row[j] + 1);
            diagonal = above;
        }
    }
    row[b.len()]
}
