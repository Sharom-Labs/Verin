//! Cedar's compact, line-based notation for OSR v1 rule sets: the fields
//! of `model` and nothing else, about a tenth of the OpenMath JSON's size.
//! It is how Cedar ships pinned rule data (`data/`), written by
//! `just osr-import` from the pinned OSR file and read back without JSON.
//!
//! Terms: `12`, `-1`, `$x` (variable), `arith1#pi` (symbol),
//! `arith1#times(a,b)` (application), `fns1#lambda[$x](body)` (binding),
//! `(F)(g)` (a residual integral: `F` is `calculus1#int(fns1#lambda...)`).
//!
//! A file starts `osr-compact 1`, then `key value` header lines up to a
//! blank line, then rules (`rule ID` ... `end`), then `profile NAME ID...`
//! lines.

use std::collections::BTreeMap;
use std::fmt::{self, Write as _};

use super::FormatError;
use super::json::is_variable_name;
use super::openmath::is_integral_of_lambda;
use crate::model::{Build, Domain, Independence, Rule, RuleSet, Status, Verification};
use crate::term::{Symbol, Term};

const MAGIC: &str = "osr-compact 1";

/// Writes `term` in the compact notation.
pub fn write_term(out: &mut impl fmt::Write, term: &Term) -> fmt::Result {
    match term {
        Term::Integer(value) => write!(out, "{value}"),
        Term::Variable(name) => write!(out, "${name}"),
        Term::Symbol(symbol) => write!(out, "{symbol}"),
        Term::Apply(head, arguments) => {
            write!(out, "{head}(")?;
            for (i, argument) in arguments.iter().enumerate() {
                if i > 0 {
                    out.write_char(',')?;
                }
                write_term(out, argument)?;
            }
            out.write_char(')')
        }
        Term::Bind(binder, variables, body) => {
            write!(out, "{binder}[")?;
            for (i, variable) in variables.iter().enumerate() {
                if i > 0 {
                    out.write_char(',')?;
                }
                write!(out, "${variable}")?;
            }
            out.write_str("](")?;
            write_term(out, body)?;
            out.write_char(')')
        }
        Term::Residual { function, argument } => {
            out.write_char('(')?;
            write_term(out, function)?;
            out.write_str(")(")?;
            write_term(out, argument)?;
            out.write_char(')')
        }
    }
}

/// Reads one term written by [`write_term`].
pub fn read_term(text: &str) -> Result<Term, FormatError> {
    let mut parser = Parser { text, at: 0 };
    let term = parser.term()?;
    if parser.at != text.len() {
        return Err(parser.error("text after the term"));
    }
    Ok(term)
}

struct Parser<'t> {
    text: &'t str,
    at: usize,
}

impl Parser<'_> {
    fn error(&self, message: &str) -> FormatError {
        FormatError::at(&format!("column {}", self.at + 1), message)
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn expect(&mut self, c: u8) -> Result<(), FormatError> {
        if self.peek() == Some(c) {
            self.at += 1;
            Ok(())
        } else {
            Err(self.error(&format!("{:?} expected", c as char)))
        }
    }

    fn word(&mut self) -> &str {
        let start = self.at;
        while self
            .peek()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == b'_')
        {
            self.at += 1;
        }
        &self.text[start..self.at]
    }

    fn variable(&mut self) -> Result<String, FormatError> {
        self.expect(b'$')?;
        let name = self.word().to_string();
        if !is_variable_name(&name) {
            return Err(self.error("a variable name expected"));
        }
        Ok(name)
    }

    fn term(&mut self) -> Result<Term, FormatError> {
        match self.peek() {
            Some(b'$') => self.variable().map(Term::Variable),
            Some(b'-' | b'0'..=b'9') => {
                let start = self.at;
                self.at += 1;
                while self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    self.at += 1;
                }
                self.text[start..self.at]
                    .parse()
                    .map(Term::Integer)
                    .map_err(|_| self.error("an integer within 64 bits expected"))
            }
            Some(b'(') => {
                self.at += 1;
                let function = self.term()?;
                self.expect(b')')?;
                self.expect(b'(')?;
                let argument = self.term()?;
                self.expect(b')')?;
                if !is_integral_of_lambda(&function) {
                    return Err(self.error("a residual integral applies calculus1#int of a lambda"));
                }
                Ok(Term::Residual {
                    function: Box::new(function),
                    argument: Box::new(argument),
                })
            }
            _ => {
                let cd = self.word().to_string();
                self.expect(b'#')?;
                let name = self.word().to_string();
                if cd.is_empty() || name.is_empty() {
                    return Err(self.error("a symbol cd#name expected"));
                }
                let symbol = Symbol { cd, name };
                match self.peek() {
                    Some(b'(') => {
                        self.at += 1;
                        let mut arguments = vec![self.term()?];
                        while self.peek() == Some(b',') {
                            self.at += 1;
                            arguments.push(self.term()?);
                        }
                        self.expect(b')')?;
                        Ok(Term::Apply(symbol, arguments))
                    }
                    Some(b'[') => {
                        self.at += 1;
                        let mut variables = vec![self.variable()?];
                        while self.peek() == Some(b',') {
                            self.at += 1;
                            variables.push(self.variable()?);
                        }
                        self.expect(b']')?;
                        self.expect(b'(')?;
                        let body = self.term()?;
                        self.expect(b')')?;
                        Ok(Term::Bind(symbol, variables, Box::new(body)))
                    }
                    _ => Ok(Term::Symbol(symbol)),
                }
            }
        }
    }
}

/// Writes `rules` (with `header` lines) in the compact form.
pub fn write_ruleset(rules: &RuleSet, header: &BTreeMap<String, String>) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "{MAGIC}");
    let mut fields = header.clone();
    fields.insert("ruleset".into(), rules.name.clone());
    fields.insert("osr_format".into(), rules.osr_format.clone());
    fields.insert("source_digest".into(), rules.build.source_digest.clone());
    fields.insert("lean_toolchain".into(), rules.build.lean_toolchain.clone());
    fields.insert(
        "mathlib_revision".into(),
        rules.build.mathlib_revision.clone(),
    );
    fields.insert("generator".into(), rules.build.generator.clone());
    let symbols: Vec<String> = rules.symbols.iter().map(Symbol::to_string).collect();
    fields.insert("symbols".into(), symbols.join(" "));
    for (key, value) in &fields {
        let _ = writeln!(out, "{key} {value}");
    }
    out.push('\n');
    for rule in &rules.rules {
        let _ = writeln!(out, "rule {}", rule.id);
        let _ = writeln!(out, "priority {}", rule.priority);
        if let Some(legacy) = &rule.legacy_id {
            let _ = writeln!(out, "legacy {legacy}");
        }
        let variables: Vec<String> = rule.variables.iter().map(|v| format!("${v}")).collect();
        let _ = writeln!(out, "variables {}", variables.join(" "));
        for constraint in &rule.independent {
            let _ = writeln!(
                out,
                "independent ${} ${}",
                constraint.variable, constraint.of
            );
        }
        let _ = writeln!(out, "pattern {}", rule.pattern);
        let _ = writeln!(out, "replacement {}", rule.replacement);
        for condition in &rule.conditions {
            let _ = writeln!(out, "condition {condition}");
        }
        for record in &rule.verification {
            let _ = writeln!(
                out,
                "record {} {} {} {}",
                record.domain.name(),
                record.status.name(),
                if record.certified {
                    "certified"
                } else {
                    "uncertified"
                },
                record.theorem.as_deref().unwrap_or("-")
            );
        }
        out.push_str("end\n");
    }
    for (profile, indices) in &rules.profiles {
        let ids: Vec<&str> = indices
            .iter()
            .map(|&i| rules.rules[i].id.as_str())
            .collect();
        let _ = writeln!(out, "profile {profile} {}", ids.join(" "));
    }
    out
}

/// Reads a compact rule set and its header lines.
pub fn read_ruleset(text: &str) -> Result<(RuleSet, BTreeMap<String, String>), FormatError> {
    let mut lines = text.lines().enumerate().peekable();
    let at = |n: usize| format!("line {}", n + 1);
    match lines.next() {
        Some((_, MAGIC)) => {}
        _ => return Err(FormatError::at("line 1", format!("{MAGIC:?} expected"))),
    }
    let mut header = BTreeMap::new();
    for (n, line) in lines.by_ref() {
        if line.is_empty() {
            break;
        }
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        header.insert(key.to_string(), value.to_string());
        let _ = n;
    }
    let field = |key: &str| {
        header
            .get(key)
            .cloned()
            .ok_or_else(|| FormatError::at("header", format!("missing {key}")))
    };
    let symbols = field("symbols")?
        .split(' ')
        .filter(|s| !s.is_empty())
        .map(|s| match read_term(s)? {
            Term::Symbol(symbol) => Ok(symbol),
            _ => Err(FormatError::at("header", "symbols are cd#name")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut rules = RuleSet {
        name: field("ruleset")?,
        osr_format: field("osr_format")?,
        build: Build {
            source_digest: field("source_digest")?,
            lean_toolchain: field("lean_toolchain")?,
            mathlib_revision: field("mathlib_revision")?,
            generator: field("generator")?,
        },
        symbols,
        rules: Vec::new(),
        profiles: BTreeMap::new(),
    };
    let mut index_of = BTreeMap::new();
    let mut current: Option<Rule> = None;
    for (n, line) in lines {
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        let Some(rule) = current.as_mut() else {
            match key {
                "rule" => current = Some(new_rule(value)),
                "profile" => {
                    let mut words = value.split(' ');
                    let name = words.next().unwrap_or_default().to_string();
                    let indices = words
                        .filter(|w| !w.is_empty())
                        .map(|id| {
                            index_of.get(id).copied().ok_or_else(|| {
                                FormatError::at(&at(n), format!("unknown rule {id}"))
                            })
                        })
                        .collect::<Result<Vec<usize>, _>>()?;
                    rules.profiles.insert(name, indices);
                }
                "" => {}
                _ => return Err(FormatError::at(&at(n), "\"rule\" or \"profile\" expected")),
            }
            continue;
        };
        match key {
            "end" => {
                let rule = current.take().expect("a rule is open");
                index_of.insert(rule.id.clone(), rules.rules.len());
                rules.rules.push(rule);
            }
            _ => rule_field(rule, key, value, n)?,
        }
    }
    if current.is_some() {
        return Err(FormatError::at("end of file", "a rule is not closed"));
    }
    Ok((rules, header))
}

fn new_rule(id: &str) -> Rule {
    Rule {
        id: id.into(),
        legacy_id: None,
        priority: 0,
        variables: Vec::new(),
        independent: Vec::new(),
        pattern: Term::Integer(0),
        replacement: Term::Integer(0),
        conditions: Vec::new(),
        verification: Vec::new(),
    }
}

/// One rule, `rule ID` through `end` (a block of a compact file), read on
/// its own: what lets [`crate::data`] read rules only when they are used.
pub fn read_rule(block: &str) -> Result<Rule, FormatError> {
    let mut lines = block.lines().enumerate();
    let mut rule = match lines.next() {
        Some((_, line)) if line.starts_with("rule ") => new_rule(&line[5..]),
        _ => return Err(FormatError::at("line 1", "\"rule ID\" expected")),
    };
    for (n, line) in lines {
        let (key, value) = line.split_once(' ').unwrap_or((line, ""));
        if key == "end" {
            return Ok(rule);
        }
        rule_field(&mut rule, key, value, n)?;
    }
    Err(FormatError::at("end of block", "a rule is not closed"))
}

/// One `key value` line inside a rule.
fn rule_field(rule: &mut Rule, key: &str, value: &str, n: usize) -> Result<(), FormatError> {
    let at = |n: usize| format!("line {}", n + 1);
    let term = |value: &str| read_term(value).map_err(|e| FormatError::at(&at(n), e.to_string()));
    match key {
        "priority" => {
            rule.priority = value
                .parse()
                .map_err(|_| FormatError::at(&at(n), "an integer priority expected"))?
        }
        "legacy" => rule.legacy_id = Some(value.into()),
        "variables" => {
            rule.variables = value
                .split(' ')
                .filter(|v| !v.is_empty())
                .map(|v| match term(v)? {
                    Term::Variable(name) => Ok(name),
                    _ => Err(FormatError::at(&at(n), "variables are $names")),
                })
                .collect::<Result<_, _>>()?
        }
        "independent" => {
            let (variable, of) = value
                .split_once(' ')
                .ok_or_else(|| FormatError::at(&at(n), "\"$v $x\" expected"))?;
            let (Term::Variable(variable), Term::Variable(of)) = (term(variable)?, term(of)?)
            else {
                return Err(FormatError::at(&at(n), "\"$v $x\" expected"));
            };
            rule.independent.push(Independence { variable, of });
        }
        "pattern" => rule.pattern = term(value)?,
        "replacement" => rule.replacement = term(value)?,
        "condition" => rule.conditions.push(term(value)?),
        "record" => {
            let words: Vec<&str> = value.split(' ').collect();
            let [domain, status, certified, theorem] = words.as_slice() else {
                return Err(FormatError::at(
                    &at(n),
                    "\"domain status certified theorem\" expected",
                ));
            };
            rule.verification.push(Verification {
                domain: Domain::parse(domain)
                    .ok_or_else(|| FormatError::at(&at(n), "unknown domain"))?,
                status: Status::parse(status)
                    .ok_or_else(|| FormatError::at(&at(n), "unknown status"))?,
                certified: *certified == "certified",
                theorem: (*theorem != "-").then(|| theorem.to_string()),
            });
        }
        _ => return Err(FormatError::at(&at(n), format!("unknown key {key:?}"))),
    }
    Ok(())
}
