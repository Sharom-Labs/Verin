//! "Did you mean" for the binding's own exact strings (setting choices),
//! by the same measure the kernel uses for operation names: edit distance
//! between lowercased names, within a third of the name's length.

const MAXIMUM_SUGGESTIONS: usize = 5;

/// The candidates close to `name`, closest first.
pub(crate) fn closest(name: &str, candidates: &[&str]) -> Vec<String> {
    let wanted: Vec<char> = name.to_lowercase().chars().collect();
    let limit = (wanted.len() / 3).max(1);
    let mut close: Vec<(usize, &str)> = candidates
        .iter()
        .filter_map(|candidate| {
            let other: Vec<char> = candidate.to_lowercase().chars().collect();
            let distance = edit_distance(&wanted, &other);
            (distance <= limit).then_some((distance, *candidate))
        })
        .collect();
    close.sort();
    close
        .into_iter()
        .take(MAXIMUM_SUGGESTIONS)
        .map(|(_, candidate)| candidate.to_owned())
        .collect()
}

fn edit_distance(a: &[char], b: &[char]) -> usize {
    let mut previous: Vec<usize> = (0..=b.len()).collect();
    let mut current = vec![0; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        current[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let substitution = previous[j] + usize::from(ca != cb);
            current[j + 1] = substitution.min(previous[j + 1] + 1).min(current[j] + 1);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    previous[b.len()]
}
