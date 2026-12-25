//! Splits text into tokens. Every non-ASCII character is looked up in the
//! character table; nothing else gives one meaning.

use verin_kernel::{Decorations, Error};

use crate::characters::{Meaning, Operator, character};
use crate::source::Source;
use crate::token::{Kind, Token};

pub(crate) fn tokenize(source: &Source) -> Result<Vec<Token>, Error> {
    let mut lexer = Lexer {
        source,
        chars: &source.chars,
        position: 0,
        tokens: Vec::new(),
    };
    lexer.run()?;
    Ok(lexer.tokens)
}

struct Lexer<'s> {
    source: &'s Source,
    chars: &'s [char],
    position: usize,
    tokens: Vec<Token>,
}

fn meaning(c: char) -> Option<Meaning> {
    character(c).map(|entry| entry.meaning)
}

/// Letters that start or continue a name: ASCII letters, `_`, Greek letters
/// from the table, and other alphabetic characters the table doesn't claim.
fn is_letter(c: char) -> bool {
    if c.is_ascii() {
        return c.is_ascii_alphabetic() || c == '_';
    }
    match meaning(c) {
        Some(Meaning::Letter(_)) => true,
        Some(_) => false,
        None => c.is_alphabetic(),
    }
}

impl Lexer<'_> {
    fn peek(&self, offset: usize) -> Option<char> {
        self.chars.get(self.position + offset).copied()
    }

    fn push(&mut self, kind: Kind, start: usize, spaces: usize) {
        self.tokens.push(Token {
            kind,
            start,
            end: self.position,
            spaces,
        });
    }

    fn run(&mut self) -> Result<(), Error> {
        // Stop before allocating the remaining token stream on giant inputs.
        let mut open = 0usize;
        // Implication is right associative even without parentheses. A
        // comma starts a sibling argument, not a deeper implication.
        let mut implications = Vec::<u16>::new();
        loop {
            let mut spaces = 0;
            while self.peek(0).is_some_and(char::is_whitespace) {
                self.position += 1;
                spaces += 1;
            }
            let start = self.position;
            let Some(c) = self.peek(0) else {
                self.push(Kind::End, start, spaces);
                return Ok(());
            };
            let kind = self.token(c, start)?;
            match kind {
                Kind::Open | Kind::OpenBracket => {
                    open += 1;
                    if open > crate::MAX_NESTING {
                        return Err(crate::too_deep());
                    }
                    implications.truncate(open);
                }
                Kind::Comma => implications.truncate(open),
                Kind::Implies => {
                    if implications.len() <= open {
                        implications.resize(open + 1, 0);
                    }
                    implications[open] += 1;
                    if usize::from(implications[open]) > crate::MAX_NESTING {
                        return Err(crate::too_deep());
                    }
                }
                Kind::Close | Kind::CloseBracket => open = open.saturating_sub(1),
                _ => {}
            }
            self.push(kind, start, spaces);
        }
    }

    fn token(&mut self, c: char, start: usize) -> Result<Kind, Error> {
        if c.is_ascii_digit() {
            return self.number(start);
        }
        if is_letter(c) {
            return Ok(self.name(String::new(), String::new()));
        }
        self.position += 1;
        let simple = match c {
            '+' => Kind::Plus,
            '-' => Kind::Minus,
            '*' if self.peek(0) == Some('*') => {
                self.position += 1;
                Kind::Power
            }
            '*' => Kind::Times,
            '/' => Kind::Divide,
            '^' => Kind::Power,
            '(' => Kind::Open,
            ')' => Kind::Close,
            '[' => Kind::OpenBracket,
            ']' => Kind::CloseBracket,
            ',' => Kind::Comma,
            '.' => Kind::Dot,
            '"' => return self.quoted(start),
            '=' => match self.peek(0) {
                Some('=') => {
                    return Err(self.source.error(
                        start,
                        start + 2,
                        "'==' is not math notation: write '=' for an equation",
                    ));
                }
                Some('>') => {
                    return Err(self.source.error(start, start + 2, "'=>' is ambiguous: write '⇒' for implies, or '>=' for greater than or equal to"));
                }
                Some('<') => {
                    return Err(self.source.error(
                        start,
                        start + 2,
                        "'=<' is not understood: write '<=' or '≤' for less than or equal to",
                    ));
                }
                _ => Kind::Equal,
            },
            '!' if self.peek(0) == Some('=') => {
                self.position += 1;
                Kind::NotEqual
            }
            '<' if self.peek(0) == Some('=') => {
                self.position += 1;
                Kind::LessOrEqual
            }
            '<' => Kind::Less,
            '>' if self.peek(0) == Some('=') => {
                self.position += 1;
                Kind::GreaterOrEqual
            }
            '>' => Kind::Greater,
            '&' => {
                return Err(self.source.error(
                    start,
                    start + 1,
                    "'&' is not math notation: write '∧' or and(a, b)",
                ));
            }
            '|' => Kind::Bar,
            '#' => return self.slot(start),
            '~' | '!' => {
                return Err(self
                    .source
                    .error(start, start + 1, "write '¬' or not(c) for not"));
            }
            _ => return self.special(c, start),
        };
        Ok(simple)
    }

    fn quoted(&mut self, start: usize) -> Result<Kind, Error> {
        let mut text = String::new();
        let invalid = |end| {
            self.source
                .error(start, end, "expected quoted text with valid escapes")
        };
        loop {
            let c = self.peek(0).ok_or_else(|| invalid(self.position))?;
            self.position += 1;
            match c {
                '"' => return Ok(Kind::Text(text)),
                '\\' => {
                    let escape = self.peek(0).ok_or_else(|| invalid(self.position))?;
                    self.position += 1;
                    text.push(match escape {
                        '"' | '\\' => escape,
                        'n' => '\n',
                        'u' => {
                            let mut code = 0;
                            for _ in 0..4 {
                                let digit = self
                                    .peek(0)
                                    .and_then(|c| c.to_digit(16))
                                    .ok_or_else(|| invalid(self.position))?;
                                self.position += 1;
                                code = code * 16 + digit;
                            }
                            char::from_u32(code).ok_or_else(|| invalid(self.position))?
                        }
                        _ => return Err(invalid(self.position)),
                    });
                }
                c => text.push(c),
            }
        }
    }

    /// A non-ASCII character, through the table.
    fn special(&mut self, c: char, start: usize) -> Result<Kind, Error> {
        let Some(entry) = character(c) else {
            return Err(self.source.error(
                start,
                start + 1,
                &format!("the character '{c}' is not understood here"),
            ));
        };
        Ok(match entry.meaning {
            Meaning::Operator(operator) => match operator {
                Operator::Subtract => Kind::Minus,
                Operator::Multiply => Kind::Times,
                Operator::Divide => Kind::Divide,
                Operator::NotEqual => Kind::NotEqual,
                Operator::LessOrEqual => Kind::LessOrEqual,
                Operator::GreaterOrEqual => Kind::GreaterOrEqual,
                Operator::Element => Kind::Element,
                Operator::And => Kind::And,
                Operator::Or => Kind::Or,
                Operator::Not => Kind::Not,
                Operator::Implies => Kind::Implies,
                Operator::MapsTo => Kind::MapsTo,
                Operator::Approaches => Kind::Approaches,
                Operator::SquareRoot => Kind::Root(2),
                Operator::CubeRoot => Kind::Root(3),
                Operator::FourthRoot => Kind::Root(4),
                Operator::Partial => {
                    let digits = self.subscripts();
                    match digits.parse::<u64>() {
                        Ok(position) if position >= 1 => Kind::Partial(position),
                        _ => {
                            return Err(self.source.error(
                                start,
                                self.position,
                                "'∂' needs the argument's position as a subscript, counted from 1: ∂₁f(x, y)",
                            ));
                        }
                    }
                }
            },
            Meaning::Name(name) => Kind::Reserved { character: c, name },
            Meaning::Superscript(first) => {
                let mut text = String::from(first);
                while let Some(Meaning::Superscript(next)) = self.peek(0).and_then(meaning) {
                    text.push(next);
                    self.position += 1;
                }
                let next = self.peek(0);
                if next.is_some_and(|n| {
                    is_letter(n) || matches!(meaning(n), Some(Meaning::Subscript(_)))
                }) {
                    // Left scripts: `¹⁴₆C`.
                    let left_subscript = self.subscripts();
                    if !self.peek(0).is_some_and(is_letter) {
                        return Err(self.source.error(
                            start,
                            self.position,
                            "a left subscript must come right before a name",
                        ));
                    }
                    return Ok(self.name(text, left_subscript));
                }
                Kind::Superscript(text)
            }
            Meaning::Subscript(_) => {
                self.position -= 1;
                let left_subscript = self.subscripts();
                if !self.peek(0).is_some_and(is_letter) {
                    return Err(self.source.error(
                        start,
                        self.position,
                        "a subscript must come right after a name, as in x₁, or right before one",
                    ));
                }
                return Ok(self.name(String::new(), left_subscript));
            }
            Meaning::Letter(_) => unreachable!("letters start names"),
            Meaning::Above(_) | Meaning::Below(_) => {
                return Err(self.source.error(
                    start,
                    start + 1,
                    "a combining mark must follow a letter",
                ));
            }
            Meaning::Prime(_) => {
                return Err(self
                    .source
                    .error(start, start + 1, "a prime must follow a name"));
            }
        })
    }

    /// `#` and the slot's number, from 1.
    fn slot(&mut self, start: usize) -> Result<Kind, Error> {
        let mut digits = String::new();
        while let Some(c) = self.peek(0).filter(char::is_ascii_digit) {
            digits.push(c);
            self.position += 1;
        }
        match digits.parse::<u32>() {
            Ok(number) if number >= 1 && !digits.starts_with('0') => Ok(Kind::Slot(number)),
            _ => Err(self.source.error(
                start,
                self.position.max(start + 1),
                "a slot is '#' and its number from 1, as in #1",
            )),
        }
    }

    /// A run of subscript characters, read back as ASCII.
    fn subscripts(&mut self) -> String {
        let mut text = String::new();
        while let Some(Meaning::Subscript(c)) = self.peek(0).and_then(meaning) {
            text.push(c);
            self.position += 1;
        }
        text
    }

    fn number(&mut self, start: usize) -> Result<Kind, Error> {
        while self.peek(0).is_some_and(|c| c.is_ascii_digit()) {
            self.position += 1;
        }
        let digits: String = self.chars[start..self.position].iter().collect();
        if self.peek(0) == Some('.') && self.peek(1).is_some_and(|c| c.is_ascii_digit()) {
            self.position += 1;
            let fraction_start = self.position;
            while self.peek(0).is_some_and(|c| c.is_ascii_digit()) {
                self.position += 1;
            }
            let fraction: String = self.chars[fraction_start..self.position].iter().collect();
            let text: String = self.chars[start..self.position].iter().collect();
            let denominator = format!("1{}", "0".repeat(fraction.len()));
            return Err(self.source.error(
                start,
                self.position,
                &format!("decimal numbers are not read yet: write the exact fraction {digits}{fraction}/{denominator} for {text}"),
            ));
        }
        Ok(Kind::Integer(digits))
    }

    /// A name with its decorations: `x̂₁′`, `α`, `speed`, `¹⁴₆C`.
    fn name(&mut self, left_superscript: String, left_subscript: String) -> Kind {
        let mut base = String::new();
        let mut letters = 0;
        let mut decorations = Decorations::default();
        if !left_superscript.is_empty() {
            decorations.left_superscript = Some(left_superscript);
        }
        if !left_subscript.is_empty() {
            decorations.left_subscript = Some(left_subscript);
        }
        let mut subscript = String::new();
        while let Some(c) = self.peek(0) {
            if subscript.is_empty() && (is_letter(c) || c.is_ascii_digit()) {
                base.push(c);
                letters += 1;
            } else if c == '\'' {
                decorations.primes = decorations.primes.saturating_add(1);
            } else {
                match meaning(c) {
                    Some(Meaning::Above(mark)) => decorations.over.push(mark),
                    Some(Meaning::Below(mark)) => decorations.under.push(mark),
                    Some(Meaning::Prime(count)) => {
                        decorations.primes = decorations.primes.saturating_add(count)
                    }
                    Some(Meaning::Subscript(s)) => subscript.push(s),
                    _ => break,
                }
            }
            self.position += 1;
        }
        // A single Greek letter stands for its name: `α` is `alpha`.
        let mut name = match (letters, base.chars().next().and_then(meaning)) {
            (1, Some(Meaning::Letter(spelled))) => spelled.to_string(),
            _ => base,
        };
        if !subscript.is_empty() {
            name.push('_');
            name.push_str(&subscript);
        }
        Kind::Name { name, decorations }
    }
}
