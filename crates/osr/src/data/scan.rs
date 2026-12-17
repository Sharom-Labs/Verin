//! Indexing a compact rule file without reading its terms: where each
//! rule's block is, the domains it is certified in, the symbols its
//! pattern uses, and whether a rule variable may hold the bound variable.
//! Run by the build script (`build.rs`), so the index of the pinned data
//! is compiled in; standalone (no crate types) for that reason.

/// One rule's block of a compact file, indexed.
pub struct Scanned<'a> {
    pub id: &'a str,
    /// Byte range of `rule ID` through `end` in the file.
    pub start: usize,
    pub end: usize,
    pub real: bool,
    pub complex: bool,
    /// Some rule variable has no independence constraint.
    pub open: bool,
    /// The pattern's symbols (`cd`, `name`), each once.
    pub pattern_symbols: Vec<(&'a str, &'a str)>,
}

/// The rules of a compact file in order, checked to be the `default`
/// profile's order.
pub fn scan(text: &str) -> Result<Vec<Scanned<'_>>, String> {
    let body_start = text.find("\n\n").ok_or("no header")? + 2;
    let mut entries = Vec::new();
    let mut profile = None;
    let mut at = body_start;
    while at < text.len() {
        let rest = &text[at..];
        if let Some(line) = rest.strip_prefix("profile default ") {
            profile = Some(line.lines().next().unwrap_or_default());
        }
        if !rest.starts_with("rule ") {
            at += rest.find('\n').map_or(rest.len(), |n| n + 1);
            continue;
        }
        let length = rest.find("\nend\n").ok_or("a rule is not closed")? + "\nend\n".len();
        entries.push(entry(&text[at..at + length], at)?);
        at += length;
    }
    let profile = profile.ok_or("no default profile")?;
    let ids: Vec<&str> = profile.split(' ').filter(|w| !w.is_empty()).collect();
    if ids.len() != entries.len() || ids.iter().zip(&entries).any(|(id, e)| *id != e.id) {
        return Err("the rules are not in the default profile's order".into());
    }
    Ok(entries)
}

fn entry(block: &str, start: usize) -> Result<Scanned<'_>, String> {
    let mut scanned = Scanned {
        id: "",
        start,
        end: start + block.len(),
        real: false,
        complex: false,
        open: false,
        pattern_symbols: Vec::new(),
    };
    let mut variables = 0;
    let mut independent = 0;
    for line in block.lines() {
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        match key {
            "rule" => scanned.id = value,
            "variables" => variables = value.split(' ').filter(|v| !v.is_empty()).count(),
            "independent" => independent += 1,
            "pattern" => {
                for symbol in symbols_in(value) {
                    if !scanned.pattern_symbols.contains(&symbol) {
                        scanned.pattern_symbols.push(symbol);
                    }
                }
            }
            "record" => {
                let words: Vec<&str> = value.split(' ').collect();
                let certified = words.get(2) == Some(&"certified");
                match words.first() {
                    Some(&"real") => scanned.real |= certified,
                    Some(&"complex") => scanned.complex |= certified,
                    _ => return Err(format!("{}: unknown domain", scanned.id)),
                }
            }
            _ => {}
        }
    }
    // Every variable but the bound one needs a constraint.
    scanned.open = variables > independent + 1;
    Ok(scanned)
}

/// The `cd#name` symbols of a compact term.
fn symbols_in(term: &str) -> Vec<(&str, &str)> {
    let bytes = term.as_bytes();
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    term.match_indices('#')
        .map(|(at, _)| {
            let mut start = at;
            while start > 0 && word(bytes[start - 1]) {
                start -= 1;
            }
            let mut end = at + 1;
            while end < bytes.len() && word(bytes[end]) {
                end += 1;
            }
            (&term[start..at], &term[at + 1..end])
        })
        .collect()
}
