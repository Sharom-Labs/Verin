//! Every special (non-ASCII) character the parser accepts, with its name,
//! LaTeX command, and meaning. The lexer reads characters only through this
//! table, so `characters()` built from it is complete by construction.

use verin_kernel::Mark;

/// One special character.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Character {
    pub character: char,
    /// A short lowercase name, close to the Unicode name.
    pub name: &'static str,
    /// The LaTeX that produces it (`{}` marks where the argument goes).
    pub latex: &'static str,
    pub meaning: Meaning,
}

/// What a special character means to the parser.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Meaning {
    Operator(Operator),
    /// A letter that stands for a name: `π` for `pi`.
    Letter(&'static str),
    /// A character that stands for a registered value: `ℝ` for `Reals`.
    Name(&'static str),
    /// Raises what comes before to a power, or is a left superscript.
    Superscript(char),
    /// Part of a name's subscript (`x₁` is `x_1`), or a left subscript.
    Subscript(char),
    /// A combining mark drawn above the letter before it.
    Above(Mark),
    /// A combining mark drawn below the letter before it.
    Below(Mark),
    /// This many primes, part of the name (not a derivative).
    Prime(u8),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operator {
    Subtract,
    Multiply,
    Divide,
    NotEqual,
    LessOrEqual,
    GreaterOrEqual,
    Element,
    And,
    Or,
    Not,
    Implies,
    /// `↦`, between a lambda's slots and its body.
    MapsTo,
    /// `→`, in a series' remainder: `O(x², x → 0⁺)`.
    Approaches,
    SquareRoot,
    CubeRoot,
    FourthRoot,
    /// `∂₁f`: the derivative of a function along an argument (by position,
    /// counted from 1, in the subscript).
    Partial,
}

/// Sorted by character (a test checks this), for binary search.
pub const CHARACTERS: &[Character] = &[
    Character {
        character: '¬',
        name: "not sign",
        latex: "\\neg",
        meaning: Meaning::Operator(Operator::Not),
    },
    Character {
        character: '²',
        name: "superscript 2",
        latex: "^{2}",
        meaning: Meaning::Superscript('2'),
    },
    Character {
        character: '³',
        name: "superscript 3",
        latex: "^{3}",
        meaning: Meaning::Superscript('3'),
    },
    Character {
        character: '·',
        name: "middle dot",
        latex: "\\cdot",
        meaning: Meaning::Operator(Operator::Multiply),
    },
    Character {
        character: '¹',
        name: "superscript 1",
        latex: "^{1}",
        meaning: Meaning::Superscript('1'),
    },
    Character {
        character: '×',
        name: "multiplication sign",
        latex: "\\times",
        meaning: Meaning::Operator(Operator::Multiply),
    },
    Character {
        character: '÷',
        name: "division sign",
        latex: "\\div",
        meaning: Meaning::Operator(Operator::Divide),
    },
    Character {
        character: 'ʰ',
        name: "superscript h",
        latex: "^{h}",
        meaning: Meaning::Superscript('h'),
    },
    Character {
        character: 'ʲ',
        name: "superscript j",
        latex: "^{j}",
        meaning: Meaning::Superscript('j'),
    },
    Character {
        character: 'ʳ',
        name: "superscript r",
        latex: "^{r}",
        meaning: Meaning::Superscript('r'),
    },
    Character {
        character: 'ʷ',
        name: "superscript w",
        latex: "^{w}",
        meaning: Meaning::Superscript('w'),
    },
    Character {
        character: 'ʸ',
        name: "superscript y",
        latex: "^{y}",
        meaning: Meaning::Superscript('y'),
    },
    Character {
        character: 'ˡ',
        name: "superscript l",
        latex: "^{l}",
        meaning: Meaning::Superscript('l'),
    },
    Character {
        character: 'ˢ',
        name: "superscript s",
        latex: "^{s}",
        meaning: Meaning::Superscript('s'),
    },
    Character {
        character: 'ˣ',
        name: "superscript x",
        latex: "^{x}",
        meaning: Meaning::Superscript('x'),
    },
    Character {
        character: '\u{0302}',
        name: "combining hat above",
        latex: "\\hat{}",
        meaning: Meaning::Above(Mark::Hat),
    },
    Character {
        character: '\u{0303}',
        name: "combining tilde above",
        latex: "\\tilde{}",
        meaning: Meaning::Above(Mark::Tilde),
    },
    Character {
        character: '\u{0304}',
        name: "combining bar above",
        latex: "\\bar{}",
        meaning: Meaning::Above(Mark::Bar),
    },
    Character {
        character: '\u{0305}',
        name: "combining line above",
        latex: "\\overline{}",
        meaning: Meaning::Above(Mark::Line),
    },
    Character {
        character: '\u{0306}',
        name: "combining breve above",
        latex: "\\breve{}",
        meaning: Meaning::Above(Mark::Breve),
    },
    Character {
        character: '\u{0307}',
        name: "combining dot above",
        latex: "\\dot{}",
        meaning: Meaning::Above(Mark::Dot),
    },
    Character {
        character: '\u{0308}',
        name: "combining double dot above",
        latex: "\\ddot{}",
        meaning: Meaning::Above(Mark::DoubleDot),
    },
    Character {
        character: '\u{030A}',
        name: "combining ring above",
        latex: "\\mathring{}",
        meaning: Meaning::Above(Mark::Ring),
    },
    Character {
        character: '\u{030C}',
        name: "combining check above",
        latex: "\\check{}",
        meaning: Meaning::Above(Mark::Check),
    },
    Character {
        character: '\u{0323}',
        name: "combining dot below",
        latex: "\\underset{\\dot{}}{}",
        meaning: Meaning::Below(Mark::Dot),
    },
    Character {
        character: '\u{0324}',
        name: "combining double dot below",
        latex: "\\underset{\\ddot{}}{}",
        meaning: Meaning::Below(Mark::DoubleDot),
    },
    Character {
        character: '\u{0325}',
        name: "combining ring below",
        latex: "\\underset{\\mathring{}}{}",
        meaning: Meaning::Below(Mark::Ring),
    },
    Character {
        character: '\u{032C}',
        name: "combining check below",
        latex: "\\underset{\\check{}}{}",
        meaning: Meaning::Below(Mark::Check),
    },
    Character {
        character: '\u{032D}',
        name: "combining hat below",
        latex: "\\underset{\\hat{}}{}",
        meaning: Meaning::Below(Mark::Hat),
    },
    Character {
        character: '\u{032E}',
        name: "combining breve below",
        latex: "\\underset{\\breve{}}{}",
        meaning: Meaning::Below(Mark::Breve),
    },
    Character {
        character: '\u{0330}',
        name: "combining tilde below",
        latex: "\\underset{\\tilde{}}{}",
        meaning: Meaning::Below(Mark::Tilde),
    },
    Character {
        character: '\u{0331}',
        name: "combining bar below",
        latex: "\\underset{\\bar{}}{}",
        meaning: Meaning::Below(Mark::Bar),
    },
    Character {
        character: '\u{0332}',
        name: "combining line below",
        latex: "\\underline{}",
        meaning: Meaning::Below(Mark::Line),
    },
    Character {
        character: 'Α',
        name: "greek capital letter alpha",
        latex: "A",
        meaning: Meaning::Letter("Alpha"),
    },
    Character {
        character: 'Β',
        name: "greek capital letter beta",
        latex: "B",
        meaning: Meaning::Letter("Beta"),
    },
    Character {
        character: 'Γ',
        name: "greek capital letter gamma",
        latex: "\\Gamma",
        meaning: Meaning::Letter("Gamma"),
    },
    Character {
        character: 'Δ',
        name: "greek capital letter delta",
        latex: "\\Delta",
        meaning: Meaning::Letter("Delta"),
    },
    Character {
        character: 'Ε',
        name: "greek capital letter epsilon",
        latex: "E",
        meaning: Meaning::Letter("Epsilon"),
    },
    Character {
        character: 'Ζ',
        name: "greek capital letter zeta",
        latex: "Z",
        meaning: Meaning::Letter("Zeta"),
    },
    Character {
        character: 'Η',
        name: "greek capital letter eta",
        latex: "H",
        meaning: Meaning::Letter("Eta"),
    },
    Character {
        character: 'Θ',
        name: "greek capital letter theta",
        latex: "\\Theta",
        meaning: Meaning::Letter("Theta"),
    },
    Character {
        character: 'Ι',
        name: "greek capital letter iota",
        latex: "I",
        meaning: Meaning::Letter("Iota"),
    },
    Character {
        character: 'Κ',
        name: "greek capital letter kappa",
        latex: "K",
        meaning: Meaning::Letter("Kappa"),
    },
    Character {
        character: 'Λ',
        name: "greek capital letter lambda",
        latex: "\\Lambda",
        meaning: Meaning::Letter("Lambda"),
    },
    Character {
        character: 'Μ',
        name: "greek capital letter mu",
        latex: "M",
        meaning: Meaning::Letter("Mu"),
    },
    Character {
        character: 'Ν',
        name: "greek capital letter nu",
        latex: "N",
        meaning: Meaning::Letter("Nu"),
    },
    Character {
        character: 'Ξ',
        name: "greek capital letter xi",
        latex: "\\Xi",
        meaning: Meaning::Letter("Xi"),
    },
    Character {
        character: 'Ο',
        name: "greek capital letter omicron",
        latex: "O",
        meaning: Meaning::Letter("Omicron"),
    },
    Character {
        character: 'Π',
        name: "greek capital letter pi",
        latex: "\\Pi",
        meaning: Meaning::Letter("Pi"),
    },
    Character {
        character: 'Ρ',
        name: "greek capital letter rho",
        latex: "P",
        meaning: Meaning::Letter("Rho"),
    },
    Character {
        character: 'Σ',
        name: "greek capital letter sigma",
        latex: "\\Sigma",
        meaning: Meaning::Letter("Sigma"),
    },
    Character {
        character: 'Τ',
        name: "greek capital letter tau",
        latex: "T",
        meaning: Meaning::Letter("Tau"),
    },
    Character {
        character: 'Υ',
        name: "greek capital letter upsilon",
        latex: "\\Upsilon",
        meaning: Meaning::Letter("Upsilon"),
    },
    Character {
        character: 'Φ',
        name: "greek capital letter phi",
        latex: "\\Phi",
        meaning: Meaning::Letter("Phi"),
    },
    Character {
        character: 'Χ',
        name: "greek capital letter chi",
        latex: "X",
        meaning: Meaning::Letter("Chi"),
    },
    Character {
        character: 'Ψ',
        name: "greek capital letter psi",
        latex: "\\Psi",
        meaning: Meaning::Letter("Psi"),
    },
    Character {
        character: 'Ω',
        name: "greek capital letter omega",
        latex: "\\Omega",
        meaning: Meaning::Letter("Omega"),
    },
    Character {
        character: 'α',
        name: "greek small letter alpha",
        latex: "\\alpha",
        meaning: Meaning::Letter("alpha"),
    },
    Character {
        character: 'β',
        name: "greek small letter beta",
        latex: "\\beta",
        meaning: Meaning::Letter("beta"),
    },
    Character {
        character: 'γ',
        name: "greek small letter gamma",
        latex: "\\gamma",
        meaning: Meaning::Letter("gamma"),
    },
    Character {
        character: 'δ',
        name: "greek small letter delta",
        latex: "\\delta",
        meaning: Meaning::Letter("delta"),
    },
    Character {
        character: 'ε',
        name: "greek small letter epsilon",
        latex: "\\epsilon",
        meaning: Meaning::Letter("epsilon"),
    },
    Character {
        character: 'ζ',
        name: "greek small letter zeta",
        latex: "\\zeta",
        meaning: Meaning::Letter("zeta"),
    },
    Character {
        character: 'η',
        name: "greek small letter eta",
        latex: "\\eta",
        meaning: Meaning::Letter("eta"),
    },
    Character {
        character: 'θ',
        name: "greek small letter theta",
        latex: "\\theta",
        meaning: Meaning::Letter("theta"),
    },
    Character {
        character: 'ι',
        name: "greek small letter iota",
        latex: "\\iota",
        meaning: Meaning::Letter("iota"),
    },
    Character {
        character: 'κ',
        name: "greek small letter kappa",
        latex: "\\kappa",
        meaning: Meaning::Letter("kappa"),
    },
    Character {
        character: 'λ',
        name: "greek small letter lambda",
        latex: "\\lambda",
        meaning: Meaning::Letter("lambda"),
    },
    Character {
        character: 'μ',
        name: "greek small letter mu",
        latex: "\\mu",
        meaning: Meaning::Letter("mu"),
    },
    Character {
        character: 'ν',
        name: "greek small letter nu",
        latex: "\\nu",
        meaning: Meaning::Letter("nu"),
    },
    Character {
        character: 'ξ',
        name: "greek small letter xi",
        latex: "\\xi",
        meaning: Meaning::Letter("xi"),
    },
    Character {
        character: 'ο',
        name: "greek small letter omicron",
        latex: "o",
        meaning: Meaning::Letter("omicron"),
    },
    Character {
        character: 'π',
        name: "greek small letter pi",
        latex: "\\pi",
        meaning: Meaning::Letter("pi"),
    },
    Character {
        character: 'ρ',
        name: "greek small letter rho",
        latex: "\\rho",
        meaning: Meaning::Letter("rho"),
    },
    Character {
        character: 'σ',
        name: "greek small letter sigma",
        latex: "\\sigma",
        meaning: Meaning::Letter("sigma"),
    },
    Character {
        character: 'τ',
        name: "greek small letter tau",
        latex: "\\tau",
        meaning: Meaning::Letter("tau"),
    },
    Character {
        character: 'υ',
        name: "greek small letter upsilon",
        latex: "\\upsilon",
        meaning: Meaning::Letter("upsilon"),
    },
    Character {
        character: 'φ',
        name: "greek small letter phi",
        latex: "\\phi",
        meaning: Meaning::Letter("phi"),
    },
    Character {
        character: 'χ',
        name: "greek small letter chi",
        latex: "\\chi",
        meaning: Meaning::Letter("chi"),
    },
    Character {
        character: 'ψ',
        name: "greek small letter psi",
        latex: "\\psi",
        meaning: Meaning::Letter("psi"),
    },
    Character {
        character: 'ω',
        name: "greek small letter omega",
        latex: "\\omega",
        meaning: Meaning::Letter("omega"),
    },
    Character {
        character: 'ᵃ',
        name: "superscript a",
        latex: "^{a}",
        meaning: Meaning::Superscript('a'),
    },
    Character {
        character: 'ᵇ',
        name: "superscript b",
        latex: "^{b}",
        meaning: Meaning::Superscript('b'),
    },
    Character {
        character: 'ᵈ',
        name: "superscript d",
        latex: "^{d}",
        meaning: Meaning::Superscript('d'),
    },
    Character {
        character: 'ᵉ',
        name: "superscript e",
        latex: "^{e}",
        meaning: Meaning::Superscript('e'),
    },
    Character {
        character: 'ᵍ',
        name: "superscript g",
        latex: "^{g}",
        meaning: Meaning::Superscript('g'),
    },
    Character {
        character: 'ᵏ',
        name: "superscript k",
        latex: "^{k}",
        meaning: Meaning::Superscript('k'),
    },
    Character {
        character: 'ᵐ',
        name: "superscript m",
        latex: "^{m}",
        meaning: Meaning::Superscript('m'),
    },
    Character {
        character: 'ᵒ',
        name: "superscript o",
        latex: "^{o}",
        meaning: Meaning::Superscript('o'),
    },
    Character {
        character: 'ᵖ',
        name: "superscript p",
        latex: "^{p}",
        meaning: Meaning::Superscript('p'),
    },
    Character {
        character: 'ᵗ',
        name: "superscript t",
        latex: "^{t}",
        meaning: Meaning::Superscript('t'),
    },
    Character {
        character: 'ᵘ',
        name: "superscript u",
        latex: "^{u}",
        meaning: Meaning::Superscript('u'),
    },
    Character {
        character: 'ᵛ',
        name: "superscript v",
        latex: "^{v}",
        meaning: Meaning::Superscript('v'),
    },
    Character {
        character: 'ᵢ',
        name: "subscript i",
        latex: "_{i}",
        meaning: Meaning::Subscript('i'),
    },
    Character {
        character: 'ᵣ',
        name: "subscript r",
        latex: "_{r}",
        meaning: Meaning::Subscript('r'),
    },
    Character {
        character: 'ᵤ',
        name: "subscript u",
        latex: "_{u}",
        meaning: Meaning::Subscript('u'),
    },
    Character {
        character: 'ᵥ',
        name: "subscript v",
        latex: "_{v}",
        meaning: Meaning::Subscript('v'),
    },
    Character {
        character: 'ᶜ',
        name: "superscript c",
        latex: "^{c}",
        meaning: Meaning::Superscript('c'),
    },
    Character {
        character: 'ᶠ',
        name: "superscript f",
        latex: "^{f}",
        meaning: Meaning::Superscript('f'),
    },
    Character {
        character: 'ᶻ',
        name: "superscript z",
        latex: "^{z}",
        meaning: Meaning::Superscript('z'),
    },
    Character {
        character: '′',
        name: "prime",
        latex: "'",
        meaning: Meaning::Prime(1),
    },
    Character {
        character: '″',
        name: "double prime",
        latex: "''",
        meaning: Meaning::Prime(2),
    },
    Character {
        character: '‴',
        name: "triple prime",
        latex: "'''",
        meaning: Meaning::Prime(3),
    },
    Character {
        character: '⁗',
        name: "quadruple prime",
        latex: "''''",
        meaning: Meaning::Prime(4),
    },
    Character {
        character: '⁰',
        name: "superscript 0",
        latex: "^{0}",
        meaning: Meaning::Superscript('0'),
    },
    Character {
        character: 'ⁱ',
        name: "superscript i",
        latex: "^{i}",
        meaning: Meaning::Superscript('i'),
    },
    Character {
        character: '⁴',
        name: "superscript 4",
        latex: "^{4}",
        meaning: Meaning::Superscript('4'),
    },
    Character {
        character: '⁵',
        name: "superscript 5",
        latex: "^{5}",
        meaning: Meaning::Superscript('5'),
    },
    Character {
        character: '⁶',
        name: "superscript 6",
        latex: "^{6}",
        meaning: Meaning::Superscript('6'),
    },
    Character {
        character: '⁷',
        name: "superscript 7",
        latex: "^{7}",
        meaning: Meaning::Superscript('7'),
    },
    Character {
        character: '⁸',
        name: "superscript 8",
        latex: "^{8}",
        meaning: Meaning::Superscript('8'),
    },
    Character {
        character: '⁹',
        name: "superscript 9",
        latex: "^{9}",
        meaning: Meaning::Superscript('9'),
    },
    Character {
        character: '⁺',
        name: "superscript +",
        latex: "^{+}",
        meaning: Meaning::Superscript('+'),
    },
    Character {
        character: '⁻',
        name: "superscript -",
        latex: "^{-}",
        meaning: Meaning::Superscript('-'),
    },
    Character {
        character: '⁼',
        name: "superscript =",
        latex: "^{=}",
        meaning: Meaning::Superscript('='),
    },
    Character {
        character: '⁽',
        name: "superscript (",
        latex: "^{(}",
        meaning: Meaning::Superscript('('),
    },
    Character {
        character: '⁾',
        name: "superscript )",
        latex: "^{)}",
        meaning: Meaning::Superscript(')'),
    },
    Character {
        character: 'ⁿ',
        name: "superscript n",
        latex: "^{n}",
        meaning: Meaning::Superscript('n'),
    },
    Character {
        character: '₀',
        name: "subscript 0",
        latex: "_{0}",
        meaning: Meaning::Subscript('0'),
    },
    Character {
        character: '₁',
        name: "subscript 1",
        latex: "_{1}",
        meaning: Meaning::Subscript('1'),
    },
    Character {
        character: '₂',
        name: "subscript 2",
        latex: "_{2}",
        meaning: Meaning::Subscript('2'),
    },
    Character {
        character: '₃',
        name: "subscript 3",
        latex: "_{3}",
        meaning: Meaning::Subscript('3'),
    },
    Character {
        character: '₄',
        name: "subscript 4",
        latex: "_{4}",
        meaning: Meaning::Subscript('4'),
    },
    Character {
        character: '₅',
        name: "subscript 5",
        latex: "_{5}",
        meaning: Meaning::Subscript('5'),
    },
    Character {
        character: '₆',
        name: "subscript 6",
        latex: "_{6}",
        meaning: Meaning::Subscript('6'),
    },
    Character {
        character: '₇',
        name: "subscript 7",
        latex: "_{7}",
        meaning: Meaning::Subscript('7'),
    },
    Character {
        character: '₈',
        name: "subscript 8",
        latex: "_{8}",
        meaning: Meaning::Subscript('8'),
    },
    Character {
        character: '₉',
        name: "subscript 9",
        latex: "_{9}",
        meaning: Meaning::Subscript('9'),
    },
    Character {
        character: '₊',
        name: "subscript +",
        latex: "_{+}",
        meaning: Meaning::Subscript('+'),
    },
    Character {
        character: '₋',
        name: "subscript -",
        latex: "_{-}",
        meaning: Meaning::Subscript('-'),
    },
    Character {
        character: '₌',
        name: "subscript =",
        latex: "_{=}",
        meaning: Meaning::Subscript('='),
    },
    Character {
        character: '₍',
        name: "subscript (",
        latex: "_{(}",
        meaning: Meaning::Subscript('('),
    },
    Character {
        character: '₎',
        name: "subscript )",
        latex: "_{)}",
        meaning: Meaning::Subscript(')'),
    },
    Character {
        character: 'ₐ',
        name: "subscript a",
        latex: "_{a}",
        meaning: Meaning::Subscript('a'),
    },
    Character {
        character: 'ₑ',
        name: "subscript e",
        latex: "_{e}",
        meaning: Meaning::Subscript('e'),
    },
    Character {
        character: 'ₒ',
        name: "subscript o",
        latex: "_{o}",
        meaning: Meaning::Subscript('o'),
    },
    Character {
        character: 'ₓ',
        name: "subscript x",
        latex: "_{x}",
        meaning: Meaning::Subscript('x'),
    },
    Character {
        character: 'ₕ',
        name: "subscript h",
        latex: "_{h}",
        meaning: Meaning::Subscript('h'),
    },
    Character {
        character: 'ₖ',
        name: "subscript k",
        latex: "_{k}",
        meaning: Meaning::Subscript('k'),
    },
    Character {
        character: 'ₗ',
        name: "subscript l",
        latex: "_{l}",
        meaning: Meaning::Subscript('l'),
    },
    Character {
        character: 'ₘ',
        name: "subscript m",
        latex: "_{m}",
        meaning: Meaning::Subscript('m'),
    },
    Character {
        character: 'ₙ',
        name: "subscript n",
        latex: "_{n}",
        meaning: Meaning::Subscript('n'),
    },
    Character {
        character: 'ₚ',
        name: "subscript p",
        latex: "_{p}",
        meaning: Meaning::Subscript('p'),
    },
    Character {
        character: 'ₛ',
        name: "subscript s",
        latex: "_{s}",
        meaning: Meaning::Subscript('s'),
    },
    Character {
        character: 'ₜ',
        name: "subscript t",
        latex: "_{t}",
        meaning: Meaning::Subscript('t'),
    },
    Character {
        character: '\u{20D7}',
        name: "combining arrow above",
        latex: "\\vec{}",
        meaning: Meaning::Above(Mark::Arrow),
    },
    Character {
        character: '\u{20EF}',
        name: "combining arrow below",
        latex: "\\underset{\\vec{}}{}",
        meaning: Meaning::Below(Mark::Arrow),
    },
    Character {
        character: 'ℂ',
        name: "double-struck capital c",
        latex: "\\mathbb{C}",
        meaning: Meaning::Name("Complexes"),
    },
    Character {
        character: 'ℕ',
        name: "double-struck capital n",
        latex: "\\mathbb{N}",
        meaning: Meaning::Name("Naturals"),
    },
    Character {
        character: 'ℚ',
        name: "double-struck capital q",
        latex: "\\mathbb{Q}",
        meaning: Meaning::Name("Rationals"),
    },
    Character {
        character: 'ℝ',
        name: "double-struck capital r",
        latex: "\\mathbb{R}",
        meaning: Meaning::Name("Reals"),
    },
    Character {
        character: 'ℤ',
        name: "double-struck capital z",
        latex: "\\mathbb{Z}",
        meaning: Meaning::Name("Integers"),
    },
    Character {
        character: 'ℯ',
        name: "script small e",
        latex: "e",
        meaning: Meaning::Name("E"),
    },
    Character {
        character: 'ⅈ',
        name: "double-struck italic small i",
        latex: "i",
        meaning: Meaning::Name("I"),
    },
    Character {
        character: '→',
        name: "rightwards arrow",
        latex: "\\to",
        meaning: Meaning::Operator(Operator::Approaches),
    },
    Character {
        character: '↦',
        name: "rightwards arrow from bar",
        latex: "\\mapsto",
        meaning: Meaning::Operator(Operator::MapsTo),
    },
    Character {
        character: '⇒',
        name: "rightwards double arrow",
        latex: "\\Rightarrow",
        meaning: Meaning::Operator(Operator::Implies),
    },
    Character {
        character: '∂',
        name: "partial differential",
        latex: "\\partial",
        meaning: Meaning::Operator(Operator::Partial),
    },
    Character {
        character: '∈',
        name: "element of",
        latex: "\\in",
        meaning: Meaning::Operator(Operator::Element),
    },
    Character {
        character: '−',
        name: "minus sign",
        latex: "-",
        meaning: Meaning::Operator(Operator::Subtract),
    },
    Character {
        character: '√',
        name: "square root",
        latex: "\\sqrt{}",
        meaning: Meaning::Operator(Operator::SquareRoot),
    },
    Character {
        character: '∛',
        name: "cube root",
        latex: "\\sqrt[3]{}",
        meaning: Meaning::Operator(Operator::CubeRoot),
    },
    Character {
        character: '∜',
        name: "fourth root",
        latex: "\\sqrt[4]{}",
        meaning: Meaning::Operator(Operator::FourthRoot),
    },
    Character {
        character: '∞',
        name: "infinity",
        latex: "\\infty",
        meaning: Meaning::Name("infinity"),
    },
    Character {
        character: '∧',
        name: "logical and",
        latex: "\\wedge",
        meaning: Meaning::Operator(Operator::And),
    },
    Character {
        character: '∨',
        name: "logical or",
        latex: "\\vee",
        meaning: Meaning::Operator(Operator::Or),
    },
    Character {
        character: '≠',
        name: "not equal to",
        latex: "\\neq",
        meaning: Meaning::Operator(Operator::NotEqual),
    },
    Character {
        character: '≤',
        name: "less-than or equal to",
        latex: "\\leq",
        meaning: Meaning::Operator(Operator::LessOrEqual),
    },
    Character {
        character: '≥',
        name: "greater-than or equal to",
        latex: "\\geq",
        meaning: Meaning::Operator(Operator::GreaterOrEqual),
    },
    Character {
        character: '⋅',
        name: "dot operator",
        latex: "\\cdot",
        meaning: Meaning::Operator(Operator::Multiply),
    },
    Character {
        character: '⩽',
        name: "less-than or slanted equal to",
        latex: "\\leqslant",
        meaning: Meaning::Operator(Operator::LessOrEqual),
    },
    Character {
        character: '⩾',
        name: "greater-than or slanted equal to",
        latex: "\\geqslant",
        meaning: Meaning::Operator(Operator::GreaterOrEqual),
    },
    Character {
        character: 'ⱼ',
        name: "subscript j",
        latex: "_{j}",
        meaning: Meaning::Subscript('j'),
    },
];

/// The table entry for `c`, if it is a special character.
pub fn character(c: char) -> Option<&'static Character> {
    CHARACTERS
        .binary_search_by(|entry| entry.character.cmp(&c))
        .ok()
        .map(|index| &CHARACTERS[index])
}

const GROUPS: &[&str] = &[
    "operators",
    "relations",
    "letters",
    "names",
    "superscripts",
    "subscripts",
    "accents",
    "primes",
];

impl Character {
    fn group(self) -> &'static str {
        use Operator::{Element, GreaterOrEqual, LessOrEqual, NotEqual};
        match self.meaning {
            Meaning::Operator(Element | GreaterOrEqual | LessOrEqual | NotEqual) => "relations",
            Meaning::Operator(_) => "operators",
            Meaning::Letter(_) => "letters",
            Meaning::Name(_) => "names",
            Meaning::Superscript(_) => "superscripts",
            Meaning::Subscript(_) => "subscripts",
            Meaning::Above(_) | Meaning::Below(_) => "accents",
            Meaning::Prime(_) => "primes",
        }
    }

    fn meaning_text(self) -> String {
        use Operator::*;
        match self.meaning {
            Meaning::Operator(operator) => match operator {
                Subtract => "subtract or negate",
                Multiply => "multiply",
                Divide => "divide",
                NotEqual => "not equal",
                LessOrEqual => "less than or equal",
                GreaterOrEqual => "greater than or equal",
                Element => "is an element of",
                And => "logical and",
                Or => "logical or",
                Not => "logical not",
                Implies => "implies",
                MapsTo => "maps to",
                Approaches => "approaches",
                SquareRoot => "square root",
                CubeRoot => "cube root",
                FourthRoot => "fourth root",
                Partial => "partial derivative",
            }
            .to_owned(),
            Meaning::Letter(name) | Meaning::Name(name) => name.to_owned(),
            Meaning::Superscript(c) => format!("superscript {c}: power or left script"),
            Meaning::Subscript(c) => format!("subscript {c}: name decoration"),
            Meaning::Above(_) | Meaning::Below(_) => self.name.to_owned(),
            Meaning::Prime(count) => format!("{count} prime mark(s) on a name"),
        }
    }
}

/// Distance to an ASCII group name. Memory stays bounded by that name, not
/// by arbitrary user input. Ties use the order in `GROUPS`.
fn distance(input: &str, group: &str) -> usize {
    let mut row: Vec<_> = (0..=group.len()).collect();
    for (index, c) in input.chars().enumerate() {
        let mut diagonal = row[0];
        row[0] = index + 1;
        for (i, byte) in group.bytes().enumerate() {
            let old = row[i + 1];
            row[i + 1] = (old.min(row[i]) + 1)
                .min(diagonal + usize::from(!c.eq_ignore_ascii_case(&char::from(byte))));
            diagonal = old;
        }
    }
    row[group.len()]
}

pub(crate) fn catalogue(
    _ctx: &verin_kernel::Ctx<'_>,
    arguments: &[verin_kernel::Value],
) -> Result<verin_kernel::Value, verin_kernel::Error> {
    use verin_kernel::{Error, ErrorKind, Value};
    let invalid = |parameter: &str, message| {
        Error::new(
            ErrorKind::InvalidArgument {
                parameter: parameter.into(),
            },
            message,
        )
    };
    let [group, search] = arguments else {
        return Err(invalid(
            "group",
            "characters takes group and search options".to_owned(),
        ));
    };
    let text = |parameter, value: &Value| match value {
        Value::Nothing => Ok(None),
        Value::Text(text) => Ok(Some(text.clone())),
        _ => Err(invalid(parameter, "expected text or None".to_owned())),
    };
    let group = text("group", group)?;
    if let Some(group) = group.as_deref().filter(|group| !GROUPS.contains(group)) {
        let closest = GROUPS
            .iter()
            .min_by_key(|name| distance(group, name))
            .expect("character groups");
        return Err(invalid(
            "group",
            format!("unknown character group {group:?}; did you mean {closest:?}?"),
        ));
    }
    let search = text("search", search)?.map(|text| text.to_lowercase());
    Ok(Value::List(
        CHARACTERS
            .iter()
            .filter_map(|entry| {
                let category = entry.group();
                if group.as_deref().is_some_and(|group| group != category) {
                    return None;
                }
                let meaning = entry.meaning_text();
                if let Some(search) = search.as_deref()
                    && ![entry.name, entry.latex, meaning.as_str()]
                        .iter()
                        .any(|field| field.to_lowercase().contains(search))
                {
                    return None;
                }
                Some(Value::List(
                    [
                        entry.character.to_string(),
                        entry.name.to_owned(),
                        entry.latex.to_owned(),
                        meaning,
                        category.to_owned(),
                    ]
                    .into_iter()
                    .map(Value::Text)
                    .collect(),
                ))
            })
            .collect(),
    ))
}
