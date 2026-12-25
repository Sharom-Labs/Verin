//! How names look: Greek letters, subscripts, superscripts, and the marks
//! that decorations add. The parser's character table reads all of these
//! back; a round-trip test keeps the two in step.

use verin_kernel::Mark;

/// (name, letter, LaTeX). Capitals without a LaTeX command of their own use
/// the Latin letter they look like.
const GREEK: [(&str, char, &str); 48] = [
    ("alpha", 'α', "\\alpha"),
    ("beta", 'β', "\\beta"),
    ("gamma", 'γ', "\\gamma"),
    ("delta", 'δ', "\\delta"),
    ("epsilon", 'ε', "\\epsilon"),
    ("zeta", 'ζ', "\\zeta"),
    ("eta", 'η', "\\eta"),
    ("theta", 'θ', "\\theta"),
    ("iota", 'ι', "\\iota"),
    ("kappa", 'κ', "\\kappa"),
    ("lambda", 'λ', "\\lambda"),
    ("mu", 'μ', "\\mu"),
    ("nu", 'ν', "\\nu"),
    ("xi", 'ξ', "\\xi"),
    ("omicron", 'ο', "o"),
    ("pi", 'π', "\\pi"),
    ("rho", 'ρ', "\\rho"),
    ("sigma", 'σ', "\\sigma"),
    ("tau", 'τ', "\\tau"),
    ("upsilon", 'υ', "\\upsilon"),
    ("phi", 'φ', "\\phi"),
    ("chi", 'χ', "\\chi"),
    ("psi", 'ψ', "\\psi"),
    ("omega", 'ω', "\\omega"),
    ("Alpha", 'Α', "A"),
    ("Beta", 'Β', "B"),
    ("Gamma", 'Γ', "\\Gamma"),
    ("Delta", 'Δ', "\\Delta"),
    ("Epsilon", 'Ε', "E"),
    ("Zeta", 'Ζ', "Z"),
    ("Eta", 'Η', "H"),
    ("Theta", 'Θ', "\\Theta"),
    ("Iota", 'Ι', "I"),
    ("Kappa", 'Κ', "K"),
    ("Lambda", 'Λ', "\\Lambda"),
    ("Mu", 'Μ', "M"),
    ("Nu", 'Ν', "N"),
    ("Xi", 'Ξ', "\\Xi"),
    ("Omicron", 'Ο', "O"),
    ("Pi", 'Π', "\\Pi"),
    ("Rho", 'Ρ', "P"),
    ("Sigma", 'Σ', "\\Sigma"),
    ("Tau", 'Τ', "T"),
    ("Upsilon", 'Υ', "\\Upsilon"),
    ("Phi", 'Φ', "\\Phi"),
    ("Chi", 'Χ', "X"),
    ("Psi", 'Ψ', "\\Psi"),
    ("Omega", 'Ω', "\\Omega"),
];

#[inline]
fn greek(name: &str) -> Option<&'static (&'static str, char, &'static str)> {
    // Greek names are 2 to 7 ASCII letters; skip the scan for anything else.
    if !(2..=7).contains(&name.len()) {
        return None;
    }
    GREEK.iter().find(|(candidate, _, _)| *candidate == name)
}

#[inline]
pub(crate) fn greek_letter(name: &str) -> Option<char> {
    greek(name).map(|entry| entry.1)
}

pub(crate) fn greek_name(letter: char) -> Option<&'static str> {
    GREEK
        .iter()
        .find(|entry| entry.1 == letter)
        .map(|entry| entry.0)
}

#[inline]
pub(crate) fn greek_latex(name: &str) -> Option<&'static str> {
    greek(name).map(|entry| entry.2)
}

/// The character standing for a registered set or value: `ℝ` for `Reals`,
/// `ℯ` for `E`.
/// The parser's character table reads the same characters back.
#[inline]
pub(crate) fn standard_character(name: &str) -> Option<(char, &'static str)> {
    Some(match name {
        "Reals" => ('ℝ', "\\mathbb{R}"),
        "Complexes" => ('ℂ', "\\mathbb{C}"),
        "Rationals" => ('ℚ', "\\mathbb{Q}"),
        "Integers" => ('ℤ', "\\mathbb{Z}"),
        "Naturals" => ('ℕ', "\\mathbb{N}"),
        "infinity" => ('∞', "\\infty"),
        "E" => ('ℯ', r"\mathrm{e}"),
        _ => return None,
    })
}

pub(crate) fn subscript(c: char) -> Option<char> {
    Some(match c {
        '0'..='9' => char::from_u32(0x2080 + (c as u32 - '0' as u32))?,
        '+' => '₊',
        '-' => '₋',
        '=' => '₌',
        '(' => '₍',
        ')' => '₎',
        'a' => 'ₐ',
        'e' => 'ₑ',
        'o' => 'ₒ',
        'x' => 'ₓ',
        'h' => 'ₕ',
        'k' => 'ₖ',
        'l' => 'ₗ',
        'm' => 'ₘ',
        'n' => 'ₙ',
        'p' => 'ₚ',
        's' => 'ₛ',
        't' => 'ₜ',
        'i' => 'ᵢ',
        'r' => 'ᵣ',
        'u' => 'ᵤ',
        'v' => 'ᵥ',
        'j' => 'ⱼ',
        _ => return None,
    })
}

pub(crate) fn subscript_digit(d: u8) -> char {
    char::from_u32(0x2080 + u32::from(d)).unwrap_or('₀')
}

pub(crate) fn superscript_digit(d: u8) -> char {
    match d {
        1 => '¹',
        2 => '²',
        3 => '³',
        _ => char::from_u32(0x2070 + u32::from(d)).unwrap_or('⁰'),
    }
}

pub(crate) fn superscript(c: char) -> Option<char> {
    Some(match c {
        '0'..='9' => superscript_digit(c as u8 - b'0'),
        '+' => '⁺',
        '-' => '⁻',
        '=' => '⁼',
        '(' => '⁽',
        ')' => '⁾',
        'a' => 'ᵃ',
        'b' => 'ᵇ',
        'c' => 'ᶜ',
        'd' => 'ᵈ',
        'e' => 'ᵉ',
        'f' => 'ᶠ',
        'g' => 'ᵍ',
        'h' => 'ʰ',
        'i' => 'ⁱ',
        'j' => 'ʲ',
        'k' => 'ᵏ',
        'l' => 'ˡ',
        'm' => 'ᵐ',
        'n' => 'ⁿ',
        'o' => 'ᵒ',
        'p' => 'ᵖ',
        'r' => 'ʳ',
        's' => 'ˢ',
        't' => 'ᵗ',
        'u' => 'ᵘ',
        'v' => 'ᵛ',
        'w' => 'ʷ',
        'x' => 'ˣ',
        'y' => 'ʸ',
        'z' => 'ᶻ',
        _ => return None,
    })
}

/// The combining character drawing `mark` above the letter.
pub(crate) fn combining_above(mark: Mark) -> char {
    match mark {
        Mark::Hat => '\u{0302}',
        Mark::Bar => '\u{0304}',
        Mark::Tilde => '\u{0303}',
        Mark::Dot => '\u{0307}',
        Mark::DoubleDot => '\u{0308}',
        Mark::Arrow => '\u{20D7}',
        Mark::Check => '\u{030C}',
        Mark::Breve => '\u{0306}',
        Mark::Ring => '\u{030A}',
        Mark::Line => '\u{0305}',
    }
}

/// The combining character drawing `mark` below the letter.
pub(crate) fn combining_below(mark: Mark) -> char {
    match mark {
        Mark::Hat => '\u{032D}',
        Mark::Bar => '\u{0331}',
        Mark::Tilde => '\u{0330}',
        Mark::Dot => '\u{0323}',
        Mark::DoubleDot => '\u{0324}',
        Mark::Arrow => '\u{20EF}',
        Mark::Check => '\u{032C}',
        Mark::Breve => '\u{032E}',
        Mark::Ring => '\u{0325}',
        Mark::Line => '\u{0332}',
    }
}

/// The name a mark has in `Decorations(...)` and in LaTeX.
pub(crate) fn mark_name(mark: Mark) -> &'static str {
    match mark {
        Mark::Hat => "hat",
        Mark::Bar => "bar",
        Mark::Tilde => "tilde",
        Mark::Dot => "dot",
        Mark::DoubleDot => "double_dot",
        Mark::Arrow => "arrow",
        Mark::Check => "check",
        Mark::Breve => "breve",
        Mark::Ring => "ring",
        Mark::Line => "line",
    }
}

/// `name` split at its first underscore when everything after it has a
/// subscript form: `x_1` is (`x`, `1`).
#[inline]
pub(crate) fn split_subscript(name: &str) -> (&str, Option<&str>) {
    match name.split_once('_') {
        // A Greek name stays spelled out (`x_alpha`), never `xₐₗₚₕₐ`.
        Some((base, sub))
            if !base.is_empty()
                && !sub.is_empty()
                && sub.chars().all(|c| subscript(c).is_some())
                && greek(sub).is_none() =>
        {
            (base, Some(sub))
        }
        _ => (name, None),
    }
}
