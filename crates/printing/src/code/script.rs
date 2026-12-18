//! Executable Python source, with every dependency declared before use.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use verin_kernel::{Ctx, Error, Expr, FunctionId, NodeView, SymbolId, Value};
use verin_storage::{SaveOptions, SavedItem, WallClock};

use super::name::{descriptor, is_python_name, write_decorations, write_string};
use crate::numbers::write_integer;

pub(crate) fn render(ctx: &Ctx<'_>, expression: Expr) -> Result<String, Error> {
    let expression = ctx.force_tree(expression)?;
    let mut script = Script {
        ctx,
        declarations:
            "from verin import Decorations, Expression, Function, Integer, Rational, Symbol\n"
                .into(),
        symbols: HashMap::new(),
        functions: HashMap::new(),
        checked: HashSet::new(),
    };
    if !script.can_write(expression)? {
        return exact_data(ctx, expression);
    }
    let mut result = String::new();
    script.write(expression, &mut result)?;
    writeln!(script.declarations, "\nresult = {result}").unwrap();
    Ok(script.declarations)
}

/// For values with no approved Python constructor (for example, fresh
/// symbols with stable origins), embed a deterministic data-only save. This
/// uses the public loader and does not require a sidecar file or cache.
fn exact_data(ctx: &Ctx<'_>, expression: Expr) -> Result<String, Error> {
    let saved = verin_storage::save(
        ctx,
        &[("result".into(), SavedItem::Value(Value::Expr(expression)))],
        &SaveOptions {
            include_cache: false,
            clock: WallClock::Fake(verin_execution::FakeClock::new()),
            ..SaveOptions::default()
        },
    )?;
    let mut script = String::from(
        "from pathlib import Path\nfrom tempfile import TemporaryDirectory\nfrom verin import load\n\n",
    );
    script.push_str("# Exact Verin value data, including its symbol definitions.\n");
    script.push_str("with TemporaryDirectory() as _verin_dir:\n");
    script.push_str("    _verin_path = Path(_verin_dir) / 'value.verin'\n");
    script.push_str("    _verin_path.write_bytes(bytes.fromhex(\n");
    for chunk in saved.bytes.chunks(32) {
        script.push_str("        \"");
        for byte in chunk {
            write!(script, "{byte:02x}").unwrap();
        }
        script.push_str("\"\n");
    }
    script.push_str("    ))\n    result = load(_verin_path, merge=True)['result']\n");
    Ok(script)
}

struct Script<'a, 'w> {
    ctx: &'a Ctx<'w>,
    declarations: String,
    symbols: HashMap<SymbolId, usize>,
    functions: HashMap<FunctionId, usize>,
    checked: HashSet<Expr>,
}

impl Script<'_, '_> {
    fn can_write(&mut self, e: Expr) -> Result<bool, Error> {
        self.ctx.check()?;
        if !self.checked.insert(e) {
            return Ok(true);
        }
        let safe = match self.ctx.view(e)? {
            NodeView::Symbol(id) => {
                let def = self.ctx.symbol_definition(id)?;
                def.fresh.is_none()
                    && match def.domain {
                        Some(domain) => self.can_write(domain)?,
                        None => true,
                    }
            }
            NodeView::Call {
                function,
                arguments,
            } => self.can_name(function)? && self.all_writable(arguments)?,
            NodeView::Function(function) => {
                self.can_name(function)? && descriptor(self.ctx, function)?.arity != Some(0)
            }
            NodeView::Apply { head, arguments } => {
                // A declared function can be called in Python. Other
                // expression heads need the exact data constructor.
                matches!(self.ctx.view(head)?, NodeView::Symbol(id) if self.function_domain(id)?.is_some())
                    && self.can_write(head)?
                    && self.all_writable(arguments)?
            }
            NodeView::Guarded { value, conditions } => {
                self.can_write(value)? && self.all_writable(conditions)?
            }
            // Python limits the length of a decimal integer literal. Use
            // exact value data for coefficients that approach this limit.
            NodeView::Integer(n) => n.to_decimal().len() < 4_000,
            NodeView::Rational(q) => {
                q.numerator().to_decimal().len() < 4_000
                    && q.denominator().to_decimal().len() < 4_000
            }
            _ => false,
        };
        Ok(safe)
    }

    fn can_name(&self, function: FunctionId) -> Result<bool, Error> {
        let def = descriptor(self.ctx, function)?;
        Ok(def.decorations.is_empty() && is_python_name(&def.name))
    }

    fn all_writable(&mut self, expressions: &[Expr]) -> Result<bool, Error> {
        for &e in expressions {
            if !self.can_write(e)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn function_domain(&self, id: SymbolId) -> Result<Option<(Expr, Option<Expr>)>, Error> {
        let Some(domain) = self.ctx.symbol_definition(id)?.domain else {
            return Ok(None);
        };
        match self.ctx.view(domain)? {
            NodeView::Call {
                function,
                arguments: [codomain, arity],
            } if descriptor(self.ctx, function)?.name == "Functions" => Ok(Some((
                *codomain,
                matches!(self.ctx.view(*arity)?, NodeView::Integer(_)).then_some(*arity),
            ))),
            _ => Ok(None),
        }
    }

    fn symbol(&mut self, id: SymbolId) -> Result<usize, Error> {
        if let Some(&index) = self.symbols.get(&id) {
            return Ok(index);
        }
        let def = self.ctx.symbol_definition(id)?;
        let function = self.function_domain(id)?;
        let mut source = String::from(if function.is_some() {
            "Function("
        } else {
            "Symbol("
        });
        write_string(def.name, &mut source);
        if !def.decorations.is_empty() {
            source.push_str(", decorations=");
            write_decorations(def.decorations, &mut source);
        }
        if let Some((codomain, arity)) = function {
            source.push_str(", codomain=");
            self.write(codomain, &mut source)?;
            if let Some(arity) = arity {
                let NodeView::Integer(arity) = self.ctx.view(arity)? else {
                    unreachable!()
                };
                source.push_str(", arity=");
                write_integer(&mut source, arity, false);
            }
        } else if let Some(domain) = def.domain {
            source.push_str(", domain=");
            self.write(domain, &mut source)?;
        }
        let index = self.symbols.len();
        self.symbols.insert(id, index);
        writeln!(self.declarations, "_symbol_{index} = {source})").unwrap();
        Ok(index)
    }

    fn function(&mut self, id: FunctionId) -> Result<usize, Error> {
        if let Some(&index) = self.functions.get(&id) {
            return Ok(index);
        }
        let index = self.functions.len();
        self.functions.insert(id, index);
        write!(self.declarations, "_head_{index} = Expression.parse(").unwrap();
        write_string(&descriptor(self.ctx, id)?.name, &mut self.declarations);
        self.declarations.push_str(")\n");
        Ok(index)
    }

    fn write(&mut self, e: Expr, out: &mut String) -> Result<(), Error> {
        self.ctx.check()?;
        match self.ctx.view(e)? {
            NodeView::Integer(value) => {
                out.push_str("Integer(");
                write_integer(out, value, false);
                out.push(')');
            }
            NodeView::Rational(value) => {
                out.push_str("Rational(");
                write_integer(out, value.numerator(), false);
                out.push_str(", ");
                write_integer(out, value.denominator(), false);
                out.push(')');
            }
            NodeView::Symbol(id) => write!(out, "_symbol_{}", self.symbol(id)?).unwrap(),
            NodeView::Function(id) => write!(out, "_head_{}", self.function(id)?).unwrap(),
            NodeView::Call {
                function,
                arguments,
            } => {
                write!(out, "_head_{}", self.function(function)?).unwrap();
                if !(arguments.is_empty() && descriptor(self.ctx, function)?.arity == Some(0)) {
                    self.arguments(arguments, out)?;
                }
            }
            NodeView::Apply { head, arguments } => {
                self.write(head, out)?;
                self.arguments(arguments, out)?;
            }
            NodeView::Guarded { value, conditions } => {
                self.write(value, out)?;
                for &condition in conditions {
                    out.push_str(".assume(");
                    self.write(condition, out)?;
                    out.push(')');
                }
            }
            _ => unreachable!("checked Python script nodes"),
        }
        Ok(())
    }

    fn arguments(&mut self, args: &[Expr], out: &mut String) -> Result<(), Error> {
        out.push('(');
        for (i, &e) in args.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            self.write(e, out)?;
        }
        out.push(')');
        Ok(())
    }
}
