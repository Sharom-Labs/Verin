//! Ranked suggestions without constructing descriptors or allocating per
//! ordinary ASCII name. Unicode case folding keeps the same fallback metric.

const MAXIMUM_SUGGESTIONS: usize = 5;
const SHORT_NAME: usize = 64;

pub(crate) fn suggestions<'a>(
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Vec<String> {
    let wanted = name.to_lowercase().chars().collect::<Vec<_>>();
    let limit = (wanted.len() / 3).max(1);
    let mut close = Vec::new();
    for candidate in candidates {
        let distance = if name.is_ascii() && candidate.is_ascii() && candidate.len() < SHORT_NAME {
            if name.len().abs_diff(candidate.len()) > limit {
                continue;
            }
            let mut previous = [0; SHORT_NAME];
            let mut current = [0; SHORT_NAME];
            distance(
                name.bytes().map(|b| b.to_ascii_lowercase()),
                || candidate.bytes().map(|b| b.to_ascii_lowercase()),
                &mut previous[..=candidate.len()],
                &mut current[..=candidate.len()],
            )
        } else {
            let other = candidate.to_lowercase().chars().collect::<Vec<_>>();
            if wanted.len().abs_diff(other.len()) > limit {
                continue;
            }
            let mut previous = vec![0; other.len() + 1];
            let mut current = vec![0; other.len() + 1];
            distance(wanted.iter(), || other.iter(), &mut previous, &mut current)
        };
        if distance <= limit {
            close.push((distance, candidate));
        }
    }
    close.sort_unstable();
    close.dedup();
    close
        .into_iter()
        .take(MAXIMUM_SUGGESTIONS)
        .map(|(_, name)| name.into())
        .collect()
}

/// Levenshtein distance: insertions, deletions, and substitutions.
fn distance<'a, C: PartialEq, B: Iterator<Item = C>>(
    a: impl Iterator<Item = C>,
    b: impl Fn() -> B,
    mut previous: &'a mut [usize],
    mut current: &'a mut [usize],
) -> usize {
    for (j, cell) in previous.iter_mut().enumerate() {
        *cell = j;
    }
    for (i, ca) in a.enumerate() {
        current[0] = i + 1;
        for (j, cb) in b().enumerate() {
            let substitution = previous[j] + usize::from(ca != cb);
            current[j + 1] = substitution.min(previous[j + 1] + 1).min(current[j] + 1);
        }
        std::mem::swap(&mut previous, &mut current);
    }
    previous[previous.len() - 1]
}
