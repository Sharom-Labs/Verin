//! The grammar, loosest first:
//!
//! ```text
//! top      = implies [ "  (" implies { "," implies } ")" ]    value, then guards
//! implies  = or [ "⇒" implies ]
//! or       = and { "∨" and }
//! and      = not { "∧" not }
//! not      = "¬" not | relation
//! relation = sum { ("=" | "≠" | "<" | "≤" | ">" | "≥" | "∈") sum }   chains join with ∧
//! sum      = product { ("+" | "-") product }
//! product  = unary { ("*" | "·" | "×" | "/" | "÷") unary }        no implicit multiplication
//! unary    = ("-" | "+") unary | power
//! power    = postfix [ ("^" | "**") unary ]                        right associative
//! postfix  = primary { superscript | "(" arguments ")" }  tight calls on function values
//! primary  = integer | slot | name [ "(" arguments ")" ] | "(" implies ")"
//!          | "(" [ implies { "," implies } [","] ] ")"             tuple
//!          | "(" parameters "↦" implies ")"                              lambda
//! parameters = name { "," name } | "(" [ name { "," name } ] ")"
//!          | ("√" | "∛" | "∜") primary
//!          | "|" sum "|"                                           magnitude, abs(sum)
//! ```
//!
//! Guards need two spaces before their parenthesis, as printed: `1  (x ≠ 0)`.
//! A series' remainder `O(...)` is read by [`big_o`].

mod big_o;
mod elliptic;
mod quantifiers;

use std::collections::HashMap;

use verin_kernel::{BuiltinFunction, Ctx, Decorations, Error, Expr, Integer, NodeView};

use crate::lexer::tokenize;
use crate::resolve;
use crate::source::Source;
use crate::token::{Kind, Token};

pub(crate) fn parse(ctx: &Ctx<'_>, text: &str, hold: bool) -> Result<Expr, Error> {
    let source = Source::new(text);
    let tokens = tokenize(&source)?;
    let mut parser = Parser {
        ctx,
        source: &source,
        tokens,
        position: 0,
        hold,
        diagnostic: false,
        names: HashMap::new(),
        binders: Vec::new(),
        depth: 0,
        nesting: 0,
        side_marks: false,
        big_o: None,
    };
    parser.top()
}

struct Parser<'c, 'w, 's> {
    ctx: &'c Ctx<'w>,
    source: &'s Source,
    tokens: Vec<Token>,
    position: usize,
    /// Hold every number and name, so nothing combines.
    hold: bool,
    diagnostic: bool,
    /// Undecorated names resolved so far.
    names: HashMap<String, Expr>,
    binders: Vec<Option<(String, Decorations)>>,
    /// Lists and magnitudes around the current position: a series'
    /// remainder is read only outside them.
    nesting: usize,
    /// Active recursive edges, independent of the series grammar.
    depth: usize,
    /// Leave a superscript `⁺` or `⁻` after a value unread (a series'
    /// approach, `x → 0⁺`).
    side_marks: bool,
    /// A series' remainder read in the current sum.
    big_o: Option<big_o::BigO>,
}

/// Most precedence levels see one operand, and most real sums and products
/// are short. Spill only long chains instead of allocating even for atoms.
struct Operands {
    inline: [Expr; 4],
    len: usize,
    overflow: Vec<Expr>,
}

impl Operands {
    fn new(first: Expr) -> Self {
        Self {
            inline: [first; 4],
            len: 1,
            overflow: Vec::new(),
        }
    }

    fn as_slice(&self) -> &[Expr] {
        if self.len <= self.inline.len() {
            &self.inline[..self.len]
        } else {
            &self.overflow
        }
    }

    fn push(&mut self, item: Expr) {
        if self.len < self.inline.len() {
            self.inline[self.len] = item;
        } else {
            if self.len == self.inline.len() {
                self.overflow.extend_from_slice(&self.inline);
            }
            self.overflow.push(item);
        }
        self.len += 1;
    }

    fn replace(&mut self, item: Expr) {
        self.overflow.clear();
        self.inline[0] = item;
        self.len = 1;
    }
}

fn relation(kind: &Kind) -> Option<BuiltinFunction> {
    Some(match kind {
        Kind::Equal => BuiltinFunction::Equal,
        Kind::NotEqual => BuiltinFunction::NotEqual,
        Kind::Less => BuiltinFunction::Less,
        Kind::LessOrEqual => BuiltinFunction::LessOrEqual,
        Kind::Greater => BuiltinFunction::Greater,
        Kind::GreaterOrEqual => BuiltinFunction::GreaterOrEqual,
        Kind::Element => BuiltinFunction::Element,
        _ => return None,
    })
}

fn negated(value: &Integer) -> Integer {
    match value.to_i64().and_then(i64::checked_neg) {
        Some(n) => Integer::from_i64(n),
        None => value.negate(),
    }
}

impl<'w> Parser<'_, 'w, '_> {
    #[inline]
    fn descend<T>(
        &mut self,
        levels: usize,
        read: impl FnOnce(&mut Self) -> Result<T, Error>,
    ) -> Result<T, Error> {
        if levels > crate::MAX_NESTING + 1 - self.depth {
            return Err(crate::too_deep());
        }
        if (self.depth + levels) / 128 != self.depth / 128 {
            self.ctx.check()?;
        }
        self.depth += levels;
        let result = read(self);
        self.depth -= levels;
        result
    }

    fn peek(&self) -> &Token {
        // The lexer always ends with `End`, which is never consumed.
        &self.tokens[self.position.min(self.tokens.len() - 1)]
    }

    fn advance(&mut self) {
        if self.peek().kind != Kind::End {
            self.position += 1;
        }
    }

    /// Consumes the next token and returns it, moving its text out (the
    /// kind stays, for later error messages about the neighbors).
    fn take(&mut self) -> Token {
        let index = self.position.min(self.tokens.len() - 1);
        self.advance();
        let token = &mut self.tokens[index];
        let kind = match &mut token.kind {
            Kind::Integer(digits) => Kind::Integer(std::mem::take(digits)),
            Kind::Name { name, decorations } => Kind::Name {
                name: std::mem::take(name),
                decorations: std::mem::take(decorations),
            },
            Kind::Superscript(text) => Kind::Superscript(std::mem::take(text)),
            other => other.clone(),
        };
        Token {
            kind,
            start: token.start,
            end: token.end,
            spaces: token.spaces,
        }
    }

    /// A bare name; undecorated names are cached for the rest of the text.
    fn name(&mut self, name: &str, decorations: &Decorations) -> Result<Expr, Error> {
        if !decorations.is_empty() {
            return resolve::name(self.ctx, name, decorations);
        }
        if let Some(&e) = self.names.get(name) {
            return Ok(e);
        }
        let e = resolve::name(self.ctx, name, decorations)?;
        self.names.insert(name.to_string(), e);
        Ok(e)
    }

    fn text(&self, token: &Token) -> String {
        self.source.chars[token.start..token.end].iter().collect()
    }

    fn construct(&self, function: BuiltinFunction, arguments: &[Expr]) -> Result<Expr, Error> {
        self.ctx.construct_builtin(function, arguments)
    }

    /// Holds a number or name when parsing with `hold`.
    fn leaf(&self, e: Expr) -> Result<Expr, Error> {
        if self.hold {
            self.construct(BuiltinFunction::Hold, &[e])
        } else {
            Ok(e)
        }
    }

    fn top(&mut self) -> Result<Expr, Error> {
        let value = self.implies()?;
        let token = self.peek();
        if token.kind == Kind::Open && token.spaces >= 2 {
            self.advance();
            let hold = std::mem::replace(&mut self.hold, false);
            let conditions = self.list(Kind::Close)?;
            self.hold = hold;
            if self.peek().kind != Kind::End {
                let token = self.peek().clone();
                return Err(self.source.error(
                    token.start,
                    token.end,
                    "nothing may follow a value's conditions",
                ));
            }
            return self.ctx.guarded(value, &conditions);
        }
        self.expect(Kind::End)?;
        Ok(value)
    }

    /// Read named lexical parameters, or the legacy ordered slot syntax.
    /// Only commit after seeing the arrow, so ordinary tuples still parse.
    fn lambda(&mut self, open: &Token) -> Result<Option<Expr>, Error> {
        let kind = |at: usize| self.tokens.get(at).map(|token| &token.kind);
        let grouped = kind(self.position) == Some(&Kind::Open);
        let mut ahead = self.position + usize::from(grouped);
        let mut parameters = Vec::new();
        let named = matches!(kind(ahead), Some(Kind::Name { .. }));
        if grouped && kind(ahead) == Some(&Kind::Close) && kind(ahead + 1) == Some(&Kind::MapsTo) {
            ahead += 1;
        } else {
            loop {
                match kind(ahead) {
                    Some(Kind::Name { name, decorations }) if named => {
                        parameters.push(Some((name.clone(), decorations.clone())))
                    }
                    Some(Kind::Slot(number))
                        if !named && *number as usize == parameters.len() + 1 =>
                    {
                        parameters.push(None)
                    }
                    _ => return Ok(None),
                }
                ahead += 1;
                match (kind(ahead), grouped) {
                    (Some(Kind::Comma), _) => ahead += 1,
                    (Some(Kind::MapsTo), false) => break,
                    (Some(Kind::Close), true) if kind(ahead + 1) == Some(&Kind::MapsTo) => {
                        ahead += 1;
                        break;
                    }
                    _ => return Ok(None),
                }
            }
        }
        if named
            && parameters
                .iter()
                .enumerate()
                .any(|(i, v)| parameters[..i].contains(v))
        {
            return Err(self.source.error(
                open.start,
                self.tokens[ahead].end,
                "lambda parameters must be distinct",
            ));
        }
        let arity = parameters.len() as u32;
        self.position = ahead + 1;
        let previous = self.binders.len();
        self.binders.extend(parameters.into_iter().rev());
        self.nesting += 1;
        let body = self.item();
        self.nesting -= 1;
        self.binders.truncate(previous);
        let body = body?;
        if self.peek().kind != Kind::Close {
            return Err(self.source.error(
                open.start,
                self.peek().end,
                "a lambda (t ↦ body) needs its closing ')'",
            ));
        }
        self.advance();
        Ok(Some(self.ctx.lambda(arity, body)?))
    }

    /// Arguments of `ImageSet(element, symbols..., where=condition)`.
    /// The optional restriction is written last, not as an equation.
    fn image_arguments(&mut self) -> Result<Vec<Expr>, Error> {
        let mut args = Vec::new();
        while self.peek().kind != Kind::Close {
            let keyword = matches!(&self.peek().kind, Kind::Name {name, decorations} if name == "where" && decorations.is_empty())
                && self.tokens.get(self.position + 1).map(|token| &token.kind)
                    == Some(&Kind::Equal);
            if keyword {
                let token = self.peek().clone();
                if args.len() < 2 {
                    return Err(self.source.error(
                        token.start,
                        token.end,
                        "write the element and parameters before where=",
                    ));
                }
                self.advance();
                self.advance();
            }
            let item = self.item()?;
            if keyword && matches!(self.ctx.view(item)?, NodeView::Symbol(_)) {
                let last = &self.tokens[self.position - 1];
                return Err(self.source.error(
                    last.start,
                    last.end,
                    "where= takes a condition, such as t != 0",
                ));
            }
            args.push(item);
            if self.peek().kind == Kind::Comma {
                self.advance();
                if !keyword {
                    continue;
                }
            }
            break;
        }
        self.expect(Kind::Close)?;
        Ok(args)
    }

    fn list(&mut self, close: Kind) -> Result<Vec<Expr>, Error> {
        self.nesting += 1;
        let items = self.list_items(close);
        self.nesting -= 1;
        items
    }

    fn list_items(&mut self, close: Kind) -> Result<Vec<Expr>, Error> {
        let mut items = Vec::new();
        if self.peek().kind == close {
            self.advance();
            return Ok(items);
        }
        loop {
            items.push(self.item()?);
            if self.peek().kind == Kind::Comma {
                self.advance();
                // A trailing comma: `(x,)` is a one-element tuple.
                if self.peek().kind == close {
                    self.advance();
                    return Ok(items);
                }
                continue;
            }
            self.expect(close)?;
            return Ok(items);
        }
    }

    /// A value in a list, with the conditions that may follow it after two
    /// spaces (a branch value of a piecewise value keeps its guards).
    fn item(&mut self) -> Result<Expr, Error> {
        let value = self.implies()?;
        let token = self.peek();
        if token.kind == Kind::Open && token.spaces >= 2 {
            self.advance();
            let hold = std::mem::replace(&mut self.hold, false);
            let conditions = self.list(Kind::Close)?;
            self.hold = hold;
            return self.ctx.guarded(value, &conditions);
        }
        Ok(value)
    }

    /// After `arctan(`, distinguish a unary call from the keyword-only
    /// point angle. Do not interpret the coordinate labels as equalities.
    fn arctan_arguments(&mut self, start: usize) -> Result<Expr, Error> {
        let keyword = |parser: &Self| {
            matches!(parser.peek().kind, Kind::Name { .. })
                && parser
                    .tokens
                    .get(parser.position + 1)
                    .is_some_and(|t| t.kind == Kind::Equal)
        };
        let wrong = |parser: &Self| {
            parser.source.error(
                start,
                parser.peek().end,
                "use arctan(z) or arctan(x=…, y=…) with both coordinate keywords",
            )
        };
        if !keyword(self) {
            let arguments = self.list(Kind::Close)?;
            if arguments.len() != 1 {
                return Err(wrong(self));
            }
            return resolve::call(
                self.ctx,
                self.source,
                "arctan",
                &Decorations::default(),
                &arguments,
                (start, self.tokens[self.position - 1].end),
            );
        }
        let mut x = None;
        let mut y = None;
        for index in 0..2 {
            if !keyword(self) {
                return Err(wrong(self));
            }
            let Kind::Name { name, decorations } = self.take().kind else {
                unreachable!()
            };
            let slot = match name.as_str() {
                "x" if decorations.is_empty() && x.is_none() => &mut x,
                "y" if decorations.is_empty() && y.is_none() => &mut y,
                _ => return Err(wrong(self)),
            };
            self.advance();
            *slot = Some(self.item()?);
            if index == 0 {
                if self.peek().kind != Kind::Comma {
                    return Err(wrong(self));
                }
                self.advance();
            }
        }
        if self.peek().kind == Kind::Comma {
            self.advance();
        }
        if self.peek().kind != Kind::Close {
            return Err(wrong(self));
        }
        let close = self.take();
        let (Some(x), Some(y)) = (x, y) else {
            return Err(wrong(self));
        };
        resolve::call(
            self.ctx,
            self.source,
            "arctan_xy",
            &Decorations::default(),
            &[x, y],
            (start, close.end),
        )
    }

    /// The one-line printer emits an explicit precision so reading a
    /// finished number never picks up another workspace's defaults.
    fn numeric(&mut self, name: &str) -> Result<Expr, Error> {
        let operation = if name == "Float" { "float" } else { "numeric" };
        self.nesting += 1;
        let hold = std::mem::replace(&mut self.hold, false);
        let parsed = self.numeric_arguments(operation);
        self.hold = hold;
        self.nesting -= 1;
        self.leaf(parsed?)
    }

    fn numeric_arguments(&mut self, operation: &str) -> Result<Expr, Error> {
        use verin_kernel::{ErrorKind, Value};
        let source = self.item()?;
        self.expect(Kind::Comma)?;
        let option = self.take();
        let Kind::Name { name, decorations } = option.kind else {
            return Err(self
                .source
                .error(option.start, option.end, "give bits= or digits="));
        };
        if !decorations.is_empty() || !matches!(name.as_str(), "digits" | "bits") {
            return Err(self
                .source
                .error(option.start, option.end, "give bits= or digits="));
        }
        self.expect(Kind::Equal)?;
        let number = self.take();
        let Kind::Integer(text) = number.kind else {
            return Err(self.source.error(
                number.start,
                number.end,
                "precision must be a positive integer",
            ));
        };
        let precision =
            Integer::parse_decimal(&text, self.ctx.run()).map_err(|error| match error {
                verin_kernel::ParseIntegerError::Interrupted(interrupt) => Error::from(interrupt),
                _ => self.source.error(
                    number.start,
                    number.end,
                    "precision must be a positive integer",
                ),
            })?;
        self.expect(Kind::Close)?;
        let item = Value::Integer(precision);
        let (digits, bits) = if name == "digits" {
            (item, Value::Nothing)
        } else {
            (Value::Nothing, item)
        };
        let arguments = [Value::Expr(source), digits, bits, Value::Nothing];
        let arguments = if operation == "float" {
            &arguments[..]
        } else {
            &arguments[..3]
        };
        match self.ctx.call_named(operation, arguments)? {
            Value::Expr(value) => Ok(value),
            _ => Err(Error::new(
                ErrorKind::Internal,
                "numeric operation did not return an expression",
            )),
        }
    }

    /// After `Piecewise(`: `(value, condition)` pairs, then optionally
    /// `otherwise=value`, then `)`.
    fn piecewise(&mut self, start: usize) -> Result<Expr, Error> {
        let mut arguments = Vec::new();
        let mut otherwise = None;
        if self.peek().kind == Kind::Close {
            self.advance();
        } else {
            loop {
                let token = self.peek().clone();
                let keyword = matches!(&token.kind, Kind::Name { name, .. } if name == "otherwise")
                    && self.tokens.get(self.position + 1).map(|next| &next.kind)
                        == Some(&Kind::Equal);
                if otherwise.is_some() {
                    return Err(self.source.error(
                        token.start,
                        token.end,
                        "the otherwise value comes last in a piecewise value",
                    ));
                }
                if keyword {
                    self.advance();
                    self.advance();
                    otherwise = Some(self.item()?);
                } else {
                    if token.kind != Kind::Open {
                        return Err(self.source.error(
                            token.start,
                            token.end,
                            "a piecewise value takes (value, condition) pairs and then otherwise=value",
                        ));
                    }
                    self.advance();
                    let pair = self.list(Kind::Close)?;
                    let [value, condition] = pair[..] else {
                        let end = self.tokens[self.position - 1].end;
                        return Err(self.source.error(
                            token.start,
                            end,
                            "each branch of a piecewise value is a (value, condition) pair",
                        ));
                    };
                    arguments.extend([value, condition]);
                }
                if self.peek().kind == Kind::Comma {
                    self.advance();
                    continue;
                }
                self.expect(Kind::Close)?;
                break;
            }
        }
        if let Some(value) = otherwise {
            arguments.push(value);
            arguments.push(self.construct(BuiltinFunction::True, &[])?);
        }
        if arguments.is_empty() {
            let end = self.tokens[self.position - 1].end;
            return Err(self.source.error(
                start,
                end,
                "a piecewise value needs at least one branch or an otherwise value",
            ));
        }
        self.construct(BuiltinFunction::Piecewise, &arguments)
    }

    fn expect(&mut self, kind: Kind) -> Result<(), Error> {
        if self.peek().kind == kind {
            self.advance();
            return Ok(());
        }
        let token = self.peek().clone();
        if token.kind.starts_value() && self.position > 0 {
            return Err(self.implicit_multiplication(&token));
        }
        let wanted = match kind {
            Kind::Close => "')'",
            Kind::End => "the end of the text",
            _ => "something else",
        };
        let found = match token.kind {
            Kind::End => "the end of the text".to_string(),
            _ => format!("'{}'", self.text(&token)),
        };
        Err(self.source.error(
            token.start,
            token.end,
            &format!("expected {wanted}, found {found}"),
        ))
    }

    fn implicit_multiplication(&self, right: &Token) -> Error {
        let left = &self.tokens[self.position - 1];
        let (left_text, right_text) = (self.text(left), self.text(right));
        let simple = |kind: &Kind| matches!(kind, Kind::Integer(_) | Kind::Name { .. });
        let message = if matches!(left.kind, Kind::Name { .. }) && right.kind == Kind::Open {
            format!(
                "implicit multiplication is not supported: write {left_text}(...) with no space for a call, or {left_text}*(...)"
            )
        } else if simple(&left.kind) && simple(&right.kind) {
            let call = if matches!(left.kind, Kind::Name { .. }) && right.spaces > 0 {
                format!(", or {left_text}({right_text}) for a call")
            } else {
                String::new()
            };
            format!(
                "implicit multiplication is not supported: write {left_text}*{right_text}{call}"
            )
        } else {
            "implicit multiplication is not supported: write * between the two factors".to_string()
        };
        self.source.error(right.start, right.end, &message)
    }

    fn implies(&mut self) -> Result<Expr, Error> {
        let left = self.or()?;
        if self.peek().kind == Kind::Implies {
            self.advance();
            let right = self.descend(1, Self::implies)?;
            return self.construct(BuiltinFunction::Implies, &[left, right]);
        }
        Ok(left)
    }

    fn or(&mut self) -> Result<Expr, Error> {
        let mut items = vec![self.and()?];
        while self.peek().kind == Kind::Or {
            self.advance();
            items.push(self.and()?);
        }
        match items.as_slice() {
            [only] => Ok(*only),
            _ => self.construct(BuiltinFunction::Or, &items),
        }
    }

    fn and(&mut self) -> Result<Expr, Error> {
        let mut items = vec![self.not()?];
        while self.peek().kind == Kind::And {
            self.advance();
            items.push(self.not()?);
        }
        match items.as_slice() {
            [only] => Ok(*only),
            _ => self.construct(BuiltinFunction::And, &items),
        }
    }

    fn not(&mut self) -> Result<Expr, Error> {
        if self.peek().kind == Kind::Not {
            self.advance();
            let operand = self.descend(1, Self::not)?;
            return self.construct(BuiltinFunction::Not, &[operand]);
        }
        self.relation()
    }

    /// `a < b < c` means `a < b ∧ b < c`.
    fn relation(&mut self) -> Result<Expr, Error> {
        let mut left = self.sum()?;
        let mut relations = Vec::new();
        while let Some(function) = relation(&self.peek().kind) {
            self.advance();
            let right = self.sum()?;
            relations.push(self.construct(function, &[left, right])?);
            left = right;
        }
        match relations.as_slice() {
            [] => Ok(left),
            [only] => Ok(*only),
            _ => self.construct(BuiltinFunction::And, &relations),
        }
    }

    fn sum(&mut self) -> Result<Expr, Error> {
        let mut remainder = None;
        let mut terms = Operands::new(self.term(&mut remainder, 0, false)?);
        loop {
            match self.peek().kind {
                Kind::Plus => {
                    self.advance();
                    let index = terms.len;
                    terms.push(self.term(&mut remainder, index, false)?);
                }
                Kind::Minus => {
                    self.advance();
                    let index = terms.len;
                    let term = self.term(&mut remainder, index, true)?;
                    if !self.hold
                        && remainder.is_none()
                        && let Some(value) = self.rounded_infix(
                            "subtract",
                            terms.as_slice(),
                            term,
                            BuiltinFunction::Add,
                        )?
                    {
                        terms.replace(value);
                    } else {
                        terms.push(self.negate(term)?);
                    }
                }
                _ => break,
            }
        }
        if let Some(index) = remainder {
            return self.series(terms.as_slice().to_vec(), index);
        }
        match terms.as_slice() {
            [only] => Ok(*only),
            _ => self.finish_arithmetic(BuiltinFunction::Add, "add", terms.as_slice()),
        }
    }

    /// One term of a sum; `remainder` becomes its index when the term is a
    /// series' remainder `O(...)` and nothing else.
    fn term(
        &mut self,
        remainder: &mut Option<usize>,
        index: usize,
        negated: bool,
    ) -> Result<Expr, Error> {
        let before = self.position;
        let read_before = self.big_o.is_some();
        let term = self.product()?;
        if !read_before && let Some(big_o) = &self.big_o {
            if big_o.start != before || big_o.end != self.position || negated {
                return Err(self.misplaced(big_o));
            }
            *remainder = Some(index);
        }
        Ok(term)
    }

    fn product(&mut self) -> Result<Expr, Error> {
        let mut factors = Operands::new(self.unary()?);
        loop {
            let token = self.peek();
            match token.kind {
                Kind::Times => {
                    self.advance();
                    factors.push(self.unary()?);
                }
                Kind::Divide => {
                    self.advance();
                    let divisor = self.unary()?;
                    if !self.hold
                        && let Some(value) = self.rounded_infix(
                            "divide",
                            factors.as_slice(),
                            divisor,
                            BuiltinFunction::Multiply,
                        )?
                    {
                        factors.replace(value);
                    } else {
                        let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                        factors
                            .push(self.construct(BuiltinFunction::Power, &[divisor, minus_one])?);
                    }
                }
                // Units after a product: `3·x [kg·m/s²]` is `3·x·kg·m/s²`.
                Kind::OpenBracket => {
                    let open = self.take();
                    factors.push(self.units(&open)?);
                }
                // Two spaces and a parenthesis start the guards (see `top`).
                Kind::Open if token.spaces >= 2 => break,
                ref kind if kind.starts_value() => {
                    let token = token.clone();
                    return Err(self.implicit_multiplication(&token));
                }
                _ => break,
            }
        }
        match factors.as_slice() {
            [only] => Ok(*only),
            _ => self.finish_arithmetic(BuiltinFunction::Multiply, "multiply", factors.as_slice()),
        }
    }

    fn finish_arithmetic(
        &self,
        combine: BuiltinFunction,
        operation: &'static str,
        arguments: &[Expr],
    ) -> Result<Expr, Error> {
        // A symbolic identity (such as +0) still performs a numerical
        // rounding when one of its operands is a Float.
        if !self.hold
            && let Some(value) =
                verin_core_functions::rounded_arithmetic(self.ctx, operation, arguments)?
        {
            return Ok(value);
        }
        self.construct(combine, arguments)
    }

    /// Subtraction and division must not round the negated term or
    /// reciprocal before rounding the difference or quotient.
    fn rounded_infix(
        &self,
        operation: &'static str,
        preceding: &[Expr],
        right: Expr,
        combine: BuiltinFunction,
    ) -> Result<Option<Expr>, Error> {
        let Some(head) = self.ctx.registry().function("verin.internal.float") else {
            return Ok(None);
        };
        let float = |value| {
            self.ctx
                .node_kind(value)
                .map(|kind| kind == verin_kernel::NodeKind::Call(head))
        };
        let mut has_float = float(right)?;
        for &value in preceding {
            has_float |= float(value)?;
        }
        if !has_float {
            return Ok(None);
        }
        let left = match preceding {
            [only] => *only,
            terms => self.construct(combine, terms)?,
        };
        verin_core_functions::rounded_arithmetic(self.ctx, operation, &[left, right])
    }

    /// `-e`: a literal number becomes its negative, anything else `-1·e`.
    fn negate(&self, e: Expr) -> Result<Expr, Error> {
        let (inner, held) = match self.ctx.view(e)? {
            NodeView::Call {
                function,
                arguments: [inner],
            } if self.hold && function == BuiltinFunction::Hold.id() => (*inner, true),
            _ => (e, false),
        };
        if (held || !self.hold)
            && let NodeView::Integer(value) = self.ctx.view(inner)?
        {
            let negative = self.ctx.integer(negated(value))?;
            return self.leaf(negative);
        }
        let minus_one = self.leaf(self.ctx.integer(Integer::from_i64(-1))?)?;
        self.construct(BuiltinFunction::Multiply, &[minus_one, e])
    }

    fn unary(&mut self) -> Result<Expr, Error> {
        match self.peek().kind {
            Kind::Minus => {
                self.advance();
                let operand = self.descend(1, Self::unary)?;
                self.negate(operand)
            }
            Kind::Plus => {
                self.advance();
                self.descend(1, Self::unary)
            }
            _ => self.power(),
        }
    }

    fn power(&mut self) -> Result<Expr, Error> {
        // Every return from a primary (group, call, lambda, magnitude,
        // index, ...) to the expression grammar passes through here. A
        // prefix radical recurses directly into another primary instead.
        let mut levels = 1;
        while matches!(self.tokens[self.position + levels - 1].kind, Kind::Root(_)) {
            levels += 1;
        }
        let base = self.descend(levels, Self::postfix)?;
        if self.peek().kind == Kind::Power {
            self.advance();
            let exponent = self.descend(1, Self::unary)?;
            return self.construct(BuiltinFunction::Power, &[base, exponent]);
        }
        Ok(base)
    }

    fn postfix(&mut self) -> Result<Expr, Error> {
        let mut value = self.applied()?;
        loop {
            let Kind::Superscript(text) = &self.peek().kind else {
                break;
            };
            if self.side_marks && (text == "+" || text == "-") {
                break;
            }
            let token = self.take();
            let Kind::Superscript(text) = &token.kind else {
                unreachable!("peeked a superscript")
            };
            let exponent = self.superscript(text, &token)?;
            value = self.construct(BuiltinFunction::Power, &[value, exponent])?;
            value = self.arguments_and_indices(value)?;
        }
        Ok(value)
    }

    /// A primary with the arguments and indices right after it: `#1(x)`,
    /// `v[1]`. They bind more tightly than a root sign or a superscript.
    fn applied(&mut self) -> Result<Expr, Error> {
        let value = self.primary()?;
        self.arguments_and_indices(value)
    }

    fn arguments_and_indices(&mut self, mut value: Expr) -> Result<Expr, Error> {
        loop {
            if self.peek().kind == Kind::Open && self.peek().spaces == 0 {
                let view = match self.ctx.view(value)? {
                    NodeView::Guarded { value, .. } => self.ctx.view(value)?,
                    view => view,
                };
                if matches!(
                    view,
                    NodeView::Lambda { .. } | NodeView::Function(_) | NodeView::Slot(_)
                ) {
                    self.advance();
                    let args = self.list(Kind::Close)?;
                    value = self.ctx.apply(value, &args)?;
                    continue;
                }
            }
            if self.peek().kind == Kind::OpenBracket
                && self.peek().spaces == 0
                && self
                    .ctx
                    .facts(value)?
                    .domain
                    .shape
                    .as_ref()
                    .is_some_and(|shape| shape.0.len() == 1)
                && let Some(function) = self.ctx.registry().function("vector_component")
            {
                self.advance();
                let index = self.unary()?;
                self.expect(Kind::CloseBracket)?;
                value = self.ctx.construct(function, &[value, index])?;
                continue;
            }
            return Ok(value);
        }
    }

    /// A superscript run read back as text (`⁻¹` is `-1`) and parsed; errors
    /// inside point at the whole run.
    fn superscript(&self, text: &str, token: &Token) -> Result<Expr, Error> {
        let inner = Source::new(text);
        let mut tokens = tokenize(&inner).map_err(|error| {
            let first = error.message.lines().next().unwrap_or_default();
            self.source.error(
                token.start,
                token.end,
                &format!("in this superscript: {first}"),
            )
        })?;
        for inner_token in &mut tokens {
            inner_token.start = token.start;
            inner_token.end = token.end;
        }
        let mut parser = Parser {
            ctx: self.ctx,
            source: self.source,
            tokens,
            position: 0,
            hold: self.hold,
            diagnostic: self.diagnostic,
            names: HashMap::new(),
            binders: self.binders.clone(),
            depth: self.depth,
            nesting: 1,
            side_marks: false,
            big_o: None,
        };
        let value = parser.sum()?;
        parser.expect(Kind::End)?;
        Ok(value)
    }

    /// `∂ᵢ` then a function: another `∂ⱼ`, or the name of an existing
    /// function (`∂₁∂₂f`).
    fn partial(&mut self, position: u64, partial: &Token) -> Result<Expr, Error> {
        let token = self.take();
        let inner = match token.kind {
            Kind::Partial(inner) => self.descend(1, |p| p.partial(inner, &token))?,
            Kind::Name {
                ref name,
                ref decorations,
            } => match self.ctx.existing_symbol(name, decorations) {
                Some(function) => function,
                None => {
                    return Err(self.source.error(
                        token.start,
                        token.end,
                        &format!("'{name}' is not defined in this workspace: declare it with Function(\"{name}\") first"),
                    ));
                }
            },
            _ => {
                return Err(self.source.error(
                    partial.start,
                    token.end,
                    "'∂ᵢ' must come right before the name of a function, as in ∂₁f(x, y)",
                ));
            }
        };
        resolve::derivative(self.ctx, inner, position)
    }

    /// Units in brackets, after `[`: unit names (looked up among units
    /// only, never symbols), `1`, parentheses, powers, and products written
    /// with `*`, `·`, `/`, or a space: `[kg m/s^2]`, `[kg·m/s²]`, `[1/s]`.
    fn units(&mut self, open: &Token) -> Result<Expr, Error> {
        let mut factors = vec![self.unit_power()?];
        loop {
            let token = self.peek().clone();
            match token.kind {
                Kind::Times => {
                    self.advance();
                    factors.push(self.unit_power()?);
                }
                Kind::Divide => {
                    self.advance();
                    let divisor = self.unit_power()?;
                    if !self.hold
                        && let Some(value) = self.rounded_infix(
                            "divide",
                            &factors,
                            divisor,
                            BuiltinFunction::Multiply,
                        )?
                    {
                        factors.clear();
                        factors.push(value);
                    } else {
                        let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                        factors
                            .push(self.construct(BuiltinFunction::Power, &[divisor, minus_one])?);
                    }
                }
                Kind::CloseBracket => {
                    self.advance();
                    break;
                }
                Kind::Name { .. } | Kind::Open => factors.push(self.unit_power()?),
                _ => {
                    return Err(self.source.error(
                        open.start,
                        token.end,
                        "units in brackets end with ']', as in 3 [kg·m/s²]",
                    ));
                }
            }
        }
        match factors.as_slice() {
            [only] => Ok(*only),
            _ => self.construct(BuiltinFunction::Multiply, &factors),
        }
    }

    /// One unit factor with its power: `m`, `s²`, `m^(1/2)`, `(m/s)^2`.
    fn unit_power(&mut self) -> Result<Expr, Error> {
        let mut token = self.take();
        let mut value = match token.kind {
            Kind::Name {
                ref name,
                ref decorations,
            } if decorations.is_empty() => {
                if self.peek().kind != Kind::Dot {
                    resolve::unit(self.ctx, self.source, name, &token)?
                } else {
                    let mut qualified = name.clone();
                    while self.peek().kind == Kind::Dot {
                        self.advance();
                        let member = self.take();
                        match member.kind {
                            Kind::Name { name, decorations } if decorations.is_empty() => {
                                qualified.push('.');
                                qualified.push_str(&name);
                                token.end = member.end;
                            }
                            _ => return Err(self.source.error(member.start, member.end, "expected a name after '.' in a qualified unit, as in [imperial.gallon]")),
                        }
                    }
                    resolve::unit(self.ctx, self.source, &qualified, &token)?
                }
            }
            Kind::Integer(ref digits) if digits == "1" => self.ctx.integer(Integer::from_i64(1))?,
            Kind::Open => {
                let inner = self.descend(1, |p| p.units_in_parentheses(&token))?;
                self.expect(Kind::Close)?;
                inner
            }
            _ => {
                return Err(self.source.error(
                    token.start,
                    token.end,
                    &format!("expected a unit name, found '{}'", self.text(&token)),
                ));
            }
        };
        while let Kind::Superscript(_) = self.peek().kind {
            let token = self.take();
            let Kind::Superscript(text) = &token.kind else {
                unreachable!("peeked a superscript")
            };
            let exponent = self.superscript(text, &token)?;
            value = self.construct(BuiltinFunction::Power, &[value, exponent])?;
        }
        if self.peek().kind == Kind::Power {
            self.advance();
            let exponent = self.descend(1, Self::unary)?;
            value = self.construct(BuiltinFunction::Power, &[value, exponent])?;
        }
        Ok(value)
    }

    /// Units inside parentheses within brackets, up to the `)`.
    fn units_in_parentheses(&mut self, open: &Token) -> Result<Expr, Error> {
        let mut factors = vec![self.unit_power()?];
        loop {
            match self.peek().kind {
                Kind::Times => {
                    self.advance();
                    factors.push(self.unit_power()?);
                }
                Kind::Divide => {
                    self.advance();
                    let divisor = self.unit_power()?;
                    if !self.hold
                        && let Some(value) = self.rounded_infix(
                            "divide",
                            &factors,
                            divisor,
                            BuiltinFunction::Multiply,
                        )?
                    {
                        factors.clear();
                        factors.push(value);
                    } else {
                        let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                        factors
                            .push(self.construct(BuiltinFunction::Power, &[divisor, minus_one])?);
                    }
                }
                Kind::Name { .. } | Kind::Open => factors.push(self.unit_power()?),
                Kind::Close => break,
                _ => {
                    let token = self.peek().clone();
                    return Err(self.source.error(
                        open.start,
                        token.end,
                        "a parenthesis in units needs its ')'",
                    ));
                }
            }
        }
        match factors.as_slice() {
            [only] => Ok(*only),
            _ => self.construct(BuiltinFunction::Multiply, &factors),
        }
    }

    /// A stopped invocation is syntax, not an operation call. In particular
    /// the parsed head is never resolved or executed.
    fn incomplete(&mut self) -> Result<Expr, Error> {
        let token = self.take();
        let Kind::Text(label) = token.kind else {
            return Err(self.source.error(
                token.start,
                token.end,
                "start with a quoted reason, as in incomplete(\"time limit\", factor(x))",
            ));
        };
        let reason = verin_incomplete::Reason::from_label(&label)?;
        self.expect(Kind::Comma)?;
        let mut name = String::new();
        loop {
            let token = self.take();
            let Kind::Name {
                name: part,
                decorations,
            } = token.kind
            else {
                return Err(self.source.error(
                    token.start,
                    token.end,
                    "expected an unevaluated call after the reason",
                ));
            };
            if !decorations.is_empty() {
                return Err(self.source.error(
                    token.start,
                    token.end,
                    "an unfinished operation takes an undecorated name",
                ));
            }
            name.push_str(&part);
            if self.peek().kind != Kind::Dot {
                break;
            }
            self.advance();
            name.push('.');
        }
        self.expect(Kind::Open)?;
        let previous = std::mem::replace(&mut self.diagnostic, true);
        let inputs = self.list(Kind::Close);
        self.diagnostic = previous;
        let mut inputs = inputs?;
        if name == "integral" {
            name = "integrate".into();
            if inputs.len() == 2
                || (inputs.len() == 3
                    && verin_incomplete::read_text(self.ctx, inputs[2])?.is_none())
            {
                inputs.insert(2, verin_incomplete::text(self.ctx, "auto")?);
            }
        }
        self.expect(Kind::Close)?;
        verin_incomplete::build(self.ctx, reason, &name, &inputs)
    }

    fn primary(&mut self) -> Result<Expr, Error> {
        let token = self.take();
        match token.kind {
            Kind::Integer(ref digits) => {
                let value = match digits.parse::<i64>() {
                    Ok(small) => Integer::from_i64(small),
                    Err(_) => {
                        Integer::parse_decimal(digits, self.ctx.run()).map_err(
                            |error| match error {
                                verin_kernel::ParseIntegerError::Interrupted(interrupt) => {
                                    Error::from(interrupt)
                                }
                                _ => self.source.error(
                                    token.start,
                                    token.end,
                                    "this number could not be read",
                                ),
                            },
                        )?
                    }
                };
                self.leaf(self.ctx.integer(value)?)
            }
            Kind::Text(ref text) if self.diagnostic => verin_incomplete::text(self.ctx, text),
            Kind::Name {
                ref name,
                ref decorations,
            } => {
                if let Some(index) = self.binders.iter().rev().position(|entry| {
                    entry
                        .as_ref()
                        .is_some_and(|(n, d)| n == name && d == decorations)
                }) {
                    let value = self.ctx.slot(index as u32)?;
                    if self.peek().kind == Kind::Open && self.peek().spaces == 0 {
                        self.advance();
                        let args = self.list(Kind::Close)?;
                        return self.ctx.apply(value, &args);
                    }
                    return self.leaf(value);
                }
                let next = self.peek();
                if next.kind == Kind::Open && next.spaces == 0 {
                    let name_position = self.position - 1;
                    self.advance();
                    if name == "incomplete" && decorations.is_empty() {
                        return self.incomplete();
                    }
                    if name == "Operator"
                        && decorations.is_empty()
                        && self.ctx.operation("operator.from_formula").is_some()
                    {
                        let formula = self.item()?;
                        self.expect(Kind::Close)?;
                        return self.ctx.restore_operator(None, formula);
                    }
                    if name == "Piecewise" && decorations.is_empty() {
                        return self.piecewise(token.start);
                    }
                    if decorations.is_empty()
                        && matches!(name.as_str(), "Float" | "numeric")
                        && self
                            .ctx
                            .registry()
                            .operation(if name == "Float" { "float" } else { "numeric" })
                            .is_some()
                    {
                        return self.numeric(name);
                    }
                    if decorations.is_empty() && self.ctx.registry().function("arctan_xy").is_some()
                    {
                        if name == "arctan" {
                            self.nesting += 1;
                            let result = self.arctan_arguments(token.start);
                            self.nesting -= 1;
                            return result;
                        }
                        if name == "arctan_xy" {
                            return Err(self.source.error(
                                token.start,
                                token.end,
                                "use arctan(x=…, y=…)",
                            ));
                        }
                    }
                    if decorations.is_empty()
                        && matches!(
                            name.as_str(),
                            "elliptic_integral_first_kind"
                                | "elliptic_integral_second_kind"
                                | "elliptic_integral_third_kind"
                        )
                        && self.ctx.registry().operation(name).is_some()
                    {
                        self.nesting += 1;
                        let result = self.elliptic_arguments(name, token.start);
                        self.nesting -= 1;
                        return result;
                    }
                    if self.is_big_o(name, decorations) {
                        return self.big_o(name_position);
                    }
                    let arguments = if name == "ImageSet"
                        && decorations.is_empty()
                        && self.ctx.registry().function("ImageSet").is_some()
                    {
                        self.nesting += 1;
                        let result = self.image_arguments();
                        self.nesting -= 1;
                        result?
                    } else if !self.binders.is_empty()
                        && decorations.is_empty()
                        && matches!(name.as_str(), "for_all" | "exists")
                    {
                        self.quantifier_arguments()?
                    } else {
                        self.list(Kind::Close)?
                    };
                    let end = self.tokens[self.position - 1].end;
                    return resolve::call(
                        self.ctx,
                        self.source,
                        name,
                        decorations,
                        &arguments,
                        (token.start, end),
                    );
                }
                let value = self.name(name, decorations)?;
                self.leaf(value)
            }
            Kind::Reserved { character, name } => {
                let value = resolve::reserved(
                    self.ctx,
                    self.source,
                    character,
                    name,
                    (token.start, token.end),
                )?;
                self.leaf(value)
            }
            Kind::Slot(number) => {
                let named = self
                    .binders
                    .iter()
                    .rev()
                    .take_while(|v| v.is_some())
                    .count() as u32;
                let index = (number - 1).checked_add(named).ok_or_else(|| {
                    self.source
                        .error(token.start, token.end, "slot is too large")
                })?;
                self.ctx.slot(index)
            }
            Kind::OpenBracket => self.units(&token),
            Kind::Open => {
                if let Some(lambda) = self.lambda(&token)? {
                    return Ok(lambda);
                }
                let items = self.list(Kind::Close)?;
                let trailing_comma = self.tokens[self.position - 2].kind == Kind::Comma;
                match items.as_slice() {
                    [only] if !trailing_comma => Ok(*only),
                    _ => self.construct(BuiltinFunction::Tuple, &items),
                }
            }
            Kind::Bar => {
                self.nesting += 1;
                let operand = self.sum();
                self.nesting -= 1;
                let operand = operand?;
                if self.peek().kind != Kind::Bar {
                    let next = self.peek().clone();
                    return Err(self.source.error(
                        token.start,
                        next.end,
                        "a magnitude |x| needs its closing '|'",
                    ));
                }
                let close = self.take();
                resolve::call(
                    self.ctx,
                    self.source,
                    "abs",
                    &Decorations::default(),
                    &[operand],
                    (token.start, close.end),
                )
            }
            Kind::Root(index) => {
                let operand = self.applied()?;
                if matches!(self.peek().kind, Kind::Superscript(_) | Kind::Power) {
                    let next = self.peek().clone();
                    return Err(self.source.error(
                        token.start,
                        next.end,
                        "a power right after a root is ambiguous: write √(x²) for the root of a power, or (√x)² for the power of a root",
                    ));
                }
                let index = self.ctx.integer(Integer::from_i64(index))?;
                let minus_one = self.ctx.integer(Integer::from_i64(-1))?;
                let exponent = self.construct(BuiltinFunction::Power, &[index, minus_one])?;
                self.construct(BuiltinFunction::Power, &[operand, exponent])
            }
            Kind::Partial(position) => {
                let head = self.partial(position, &token)?;
                let next = self.peek();
                if next.kind == Kind::Open && next.spaces == 0 {
                    self.advance();
                    let arguments = self.list(Kind::Close)?;
                    return self.ctx.apply(head, &arguments);
                }
                Ok(head)
            }
            Kind::Superscript(_) => Err(self.source.error(
                token.start,
                token.end,
                "a superscript must come right after the value it raises, as in x²",
            )),
            Kind::End => Err(self.source.error(
                token.start,
                token.end,
                "the text ended where a value was expected",
            )),
            _ => Err(self.source.error(
                token.start,
                token.end,
                &format!("expected a value, found '{}'", self.text(&token)),
            )),
        }
    }
}
