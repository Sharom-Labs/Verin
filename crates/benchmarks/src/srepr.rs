//! Reads SymPy's `srepr` text (`Add(Mul(Symbol('x'), Integer(2)), ...)`,
//! `MutableDenseMatrix([[...], ...])`) into Cedar expressions, for
//! workloads whose originals load expressions from data files in setup.
//! Harness code: setup only, never measured.

use cedar::*;

/// What a piece of `srepr` text denotes.
#[derive(Clone, Debug)]
pub enum Item {
    Expression(Expr),
    List(Vec<Item>),
    Text(String),
    Integer(Integer),
}

/// How applied undefined functions (`Function('q1')(Symbol('t'))`) are
/// read: given the function's name and the arguments, an expression.
pub type Applied<'a> = &'a dyn Fn(&Ctx<'_>, &str, &[Expr]) -> Result<Expr, String>;

/// Reads `source` (one `srepr` item).
pub fn read(ctx: &Ctx<'_>, source: &str, applied: Applied<'_>) -> Result<Item, String> {
    read_in(ctx, source, applied, None)
}

/// Reads `source` with every `Symbol('…')` in `domain` (SymPy's
/// `Symbol('x', real=True)` for `Reals`).
pub fn read_in(
    ctx: &Ctx<'_>,
    source: &str,
    applied: Applied<'_>,
    domain: Option<Expr>,
) -> Result<Item, String> {
    let mut reader = Reader {
        ctx,
        bytes: source.as_bytes(),
        at: 0,
        applied,
        domain,
    };
    let item = reader.item()?;
    reader.blank();
    if reader.at != reader.bytes.len() {
        return Err(format!("unexpected text at byte {}", reader.at));
    }
    Ok(item)
}

/// The expression `item` denotes.
pub fn expression(item: &Item) -> Result<Expr, String> {
    match item {
        Item::Expression(e) => Ok(*e),
        other => Err(format!("expected an expression, found {other:?}")),
    }
}

struct Reader<'c, 'w, 's, 'a> {
    ctx: &'c Ctx<'w>,
    bytes: &'s [u8],
    at: usize,
    applied: Applied<'a>,
    domain: Option<Expr>,
}

fn error(error: Error) -> String {
    error.message
}

impl Reader<'_, '_, '_, '_> {
    fn blank(&mut self) {
        while self.at < self.bytes.len() && self.bytes[self.at].is_ascii_whitespace() {
            self.at += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.blank();
        self.bytes.get(self.at).copied()
    }

    fn expect(&mut self, byte: u8) -> Result<(), String> {
        if self.peek() == Some(byte) {
            self.at += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at byte {}", byte as char, self.at))
        }
    }

    /// Items up to `close`, separated by commas (a trailing comma allowed).
    fn items(&mut self, close: u8) -> Result<Vec<Item>, String> {
        let mut items = Vec::new();
        loop {
            if self.peek() == Some(close) {
                self.at += 1;
                return Ok(items);
            }
            items.push(self.item()?);
            if self.peek() == Some(b',') {
                self.at += 1;
            }
        }
    }

    fn item(&mut self) -> Result<Item, String> {
        match self.peek() {
            Some(b'[') => {
                self.at += 1;
                Ok(Item::List(self.items(b']')?))
            }
            Some(b'(') => {
                self.at += 1;
                Ok(Item::List(self.items(b')')?))
            }
            Some(b'\'') => {
                self.at += 1;
                let start = self.at;
                while self.at < self.bytes.len() && self.bytes[self.at] != b'\'' {
                    self.at += 1;
                }
                let text = String::from_utf8_lossy(&self.bytes[start..self.at]).into_owned();
                self.at += 1;
                Ok(Item::Text(text))
            }
            Some(byte) if byte == b'-' || byte.is_ascii_digit() => {
                let start = self.at;
                self.at += 1;
                while self.at < self.bytes.len() && self.bytes[self.at].is_ascii_digit() {
                    self.at += 1;
                }
                let digits = std::str::from_utf8(&self.bytes[start..self.at]).unwrap_or("");
                let value = Integer::parse_decimal(digits, self.ctx.run())
                    .map_err(|_| format!("bad integer {digits}"))?;
                Ok(Item::Integer(value))
            }
            Some(_) => self.call(),
            None => Err("unexpected end of text".to_string()),
        }
    }

    fn call(&mut self) -> Result<Item, String> {
        let start = self.at;
        while self.at < self.bytes.len()
            && (self.bytes[self.at].is_ascii_alphanumeric() || self.bytes[self.at] == b'_')
        {
            self.at += 1;
        }
        let name = std::str::from_utf8(&self.bytes[start..self.at])
            .unwrap_or("")
            .to_string();
        self.expect(b'(')?;
        let arguments = self.items(b')')?;
        if name == "Function" {
            let [Item::Text(function)] = arguments.as_slice() else {
                return Err("Function takes a name".to_string());
            };
            self.expect(b'(')?;
            let applied_to = self.items(b')')?;
            let applied_to: Result<Vec<Expr>, String> = applied_to.iter().map(expression).collect();
            return (self.applied)(self.ctx, function, &applied_to?).map(Item::Expression);
        }
        self.build(&name, arguments)
    }

    fn build(&mut self, name: &str, arguments: Vec<Item>) -> Result<Item, String> {
        let ctx = self.ctx;
        let expressions =
            || -> Result<Vec<Expr>, String> { arguments.iter().map(expression).collect() };
        let e = match (name, arguments.as_slice()) {
            ("Symbol", [Item::Text(symbol)]) => {
                let options = SymbolOptions {
                    domain: self.domain,
                    ..SymbolOptions::default()
                };
                ctx.symbol(symbol, options).map_err(error)?
            }
            ("Integer", [Item::Integer(value)]) => ctx.integer(value.clone()).map_err(error)?,
            ("Rational", [Item::Integer(numerator), Item::Integer(denominator)]) => {
                let value = Rational::new(numerator.clone(), denominator.clone(), ctx.run())
                    .map_err(|error| error.to_string())?;
                ctx.rational(value).map_err(error)?
            }
            ("Add", _) => ctx
                .construct_builtin(BuiltinFunction::Add, &expressions()?)
                .map_err(error)?,
            ("Mul", _) => ctx
                .construct_builtin(BuiltinFunction::Multiply, &expressions()?)
                .map_err(error)?,
            ("Pow", _) => ctx
                .construct_builtin(BuiltinFunction::Power, &expressions()?)
                .map_err(error)?,
            ("MutableDenseMatrix" | "ImmutableDenseMatrix" | "Matrix", [Item::List(rows)]) => {
                let mut table = Vec::with_capacity(rows.len());
                for row in rows {
                    let Item::List(entries) = row else {
                        return Err("matrix rows must be lists".to_string());
                    };
                    table.push(
                        entries
                            .iter()
                            .map(expression)
                            .collect::<Result<Vec<_>, _>>()?,
                    );
                }
                ctx.matrix(&table, MatrixOptions::default())
                    .map_err(error)?
            }
            (function, _) => {
                let lower = function.to_ascii_lowercase();
                let id = ctx
                    .registry()
                    .function(&lower)
                    .ok_or_else(|| format!("no Cedar function for {function}"))?;
                ctx.construct(id, &expressions()?).map_err(error)?
            }
        };
        Ok(Item::Expression(e))
    }
}
