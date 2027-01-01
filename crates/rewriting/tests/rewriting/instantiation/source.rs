//! Random numbers and conditions with every kind of binder, using the same
//! few names inside and outside of them.

use verin_kernel::*;
use verin_rewriting::free_symbols;

use super::model::symbols;
use crate::structure::tuple;
use crate::support::*;

/// What stands here and there in the expressions besides symbols.
#[derive(Clone)]
pub enum Special {
    Nothing,
    /// A symbol applied to one argument.
    Head(Expr),
    /// A call of `f` with this many arguments.
    Call(usize),
    /// The placeholders of a rule.
    Placeholders(Vec<Expr>),
}

pub struct Source<'c, 'w> {
    pub ctx: &'c Ctx<'w>,
    pub generator: Generator,
    pub special: Special,
    /// Whether guarded values may be written here. Not yet under a call that
    /// binds a symbol, where a guard on that symbol stays, and not in a
    /// lambda, where a function that ignores the lambda would drop it.
    pub guards: bool,
}

impl<'c, 'w> Source<'c, 'w> {
    pub fn new(ctx: &'c Ctx<'w>, seed: u64) -> Source<'c, 'w> {
        Source {
            ctx,
            generator: Generator::new(seed),
            special: Special::Nothing,
            guards: true,
        }
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.generator.below(items.len() as u64) as usize]
    }

    fn symbol(&mut self) -> Expr {
        let symbols = symbols(self.ctx);
        self.pick(&symbols)
    }

    /// A number under `slots` enclosing parameters.
    pub fn number(&mut self, size: u32, slots: u32) -> Expr {
        let ctx = self.ctx;
        if size == 0 {
            if let Special::Placeholders(placeholders) = &self.special
                && self.generator.below(2) == 0
            {
                let placeholders = placeholders.clone();
                return self.pick(&placeholders);
            }
            return match self.generator.below(5) {
                0 => int(ctx, self.generator.below(3) as i64),
                1 | 2 if slots > 0 => {
                    let slot = self.generator.below(u64::from(slots));
                    ctx.slot(slot as u32).unwrap()
                }
                _ => self.symbol(),
            };
        }
        match self.generator.below(9) {
            0 => add(ctx, &[self.number(size - 1, slots), self.number(0, slots)]),
            1 => multiply(ctx, &[self.number(size - 1, slots), self.number(0, slots)]),
            2 | 3 => {
                let arity = 1 + self.generator.below(2) as u32;
                let name = self.pick(&["integrate", "h"]);
                let body = self.lambda(arity, size - 1, slots);
                call(ctx, name, &[body, self.number(0, slots)])
            }
            4 => {
                let truth = ctx.construct_builtin(BuiltinFunction::True, &[]).unwrap();
                let branches = [
                    self.number(0, slots),
                    self.condition(size - 1, slots),
                    self.number(size - 1, slots),
                    truth,
                ];
                ctx.construct_builtin(BuiltinFunction::Piecewise, &branches)
                    .unwrap()
            }
            5 | 6 => self.binder(size, slots),
            7 if self.guards => {
                let value = self.number(size - 1, slots);
                let sides = [self.number(0, slots), self.number(0, slots)];
                let condition = relation(ctx, BuiltinFunction::NotEqual, sides[0], sides[1]);
                // The two sides may be the same number.
                ctx.guarded(value, &[condition]).unwrap_or(value)
            }
            _ => match self.special {
                Special::Head(head) => ctx.apply(head, &[self.number(size - 1, slots)]).unwrap(),
                Special::Call(arity) => {
                    let mut arguments = vec![self.number(size - 1, slots)];
                    arguments.resize_with(arity, || self.number(0, slots));
                    call(ctx, "f", &arguments)
                }
                _ => self.number(size - 1, slots),
            },
        }
    }

    /// A number from a call that binds a symbol by its name.
    fn binder(&mut self, size: u32, slots: u32) -> Expr {
        let ctx = self.ctx;
        let guards = std::mem::replace(&mut self.guards, false);
        let bound = self.symbol();
        let body = self.number(size - 1, slots);
        let result = match self.generator.below(5) {
            0 => call(ctx, "limit", &[body, bound, self.number(0, slots)]),
            1 => call(ctx, "integral", &[body, bound]),
            2 => call(ctx, "ImageSet", &[body, bound]),
            3 => {
                let condition = self.condition(0, slots);
                call(ctx, "ImageSet", &[body, bound, condition])
            }
            _ => {
                let mut unknowns = vec![bound, self.symbol()];
                unknowns.dedup();
                let equations = tuple(ctx, &[body, self.number(0, slots)]);
                call(ctx, "solve", &[equations, tuple(ctx, &unknowns)])
            }
        };
        self.guards = guards;
        result
    }

    fn condition(&mut self, size: u32, slots: u32) -> Expr {
        let ctx = self.ctx;
        let guards = std::mem::replace(&mut self.guards, false);
        let result = if size == 0 || self.generator.below(3) == 0 {
            let mut sides = [self.number(size, slots), self.number(0, slots)];
            match self.special {
                Special::Head(head) => sides[1] = ctx.apply(head, &sides[1..]).unwrap(),
                Special::Call(arity) => sides[1] = call(ctx, "f", &vec![sides[1]; arity]),
                _ => {}
            }
            let relations = [BuiltinFunction::Equal, BuiltinFunction::NotEqual];
            relation(ctx, self.pick(&relations), sides[0], sides[1])
        } else {
            let quantifier = self.pick(&[BuiltinFunction::ForAll, BuiltinFunction::Exists]);
            let bound = self.symbol();
            let body = self.condition(size - 1, slots);
            ctx.construct_builtin(quantifier, &[bound, body]).unwrap()
        };
        self.guards = guards;
        result
    }

    pub fn lambda(&mut self, arity: u32, size: u32, slots: u32) -> Expr {
        let guards = std::mem::replace(&mut self.guards, false);
        let body = self.number(size, slots + arity);
        self.guards = guards;
        self.ctx.lambda(arity, body).unwrap()
    }
}

/// Whether putting in what `replaced(part, depth)` gives, `depth` slots
/// inside `e`, would capture a symbol. Reads the expression as a tree.
pub fn captures(ctx: &Ctx<'_>, e: Expr, replaced: &dyn Fn(Expr, u32) -> Option<Expr>) -> bool {
    fn walk(
        ctx: &Ctx<'_>,
        e: Expr,
        depth: u32,
        bound: &[Expr],
        replaced: &dyn Fn(Expr, u32) -> Option<Expr>,
    ) -> bool {
        if !bound.contains(&e)
            && let Some(value) = replaced(e, depth)
        {
            let free = free_symbols(ctx, value).unwrap();
            if free.iter().any(|symbol| bound.contains(symbol)) {
                return true;
            }
        }
        let inside =
            |e: Expr, symbols: &[Expr]| walk(ctx, e, depth, &[bound, symbols].concat(), replaced);
        match ctx.view(e).unwrap() {
            NodeView::Call {
                function,
                arguments,
            } => {
                let name = &ctx.registry().function_descriptor(function).unwrap().name;
                match (name.as_str(), arguments) {
                    ("for_all" | "exists", &[x, body]) => inside(body, &[x]),
                    ("limit", &[body, x, to]) => inside(body, &[x]) || inside(to, &[]),
                    ("integral", &[body, x]) => inside(body, &[x]) || inside(x, &[]),
                    ("ImageSet", &[body, x]) => inside(body, &[x]),
                    ("ImageSet", &[body, x, condition]) => {
                        inside(body, &[x]) || inside(condition, &[x])
                    }
                    ("solve", &[equations, unknowns]) => match ctx.view(unknowns).unwrap() {
                        NodeView::Call { arguments, .. } => inside(equations, arguments),
                        _ => panic!("no tuple"),
                    },
                    _ => arguments.iter().any(|&a| inside(a, &[])),
                }
            }
            NodeView::Apply { head, arguments } => {
                inside(head, &[]) || arguments.iter().any(|&a| inside(a, &[]))
            }
            NodeView::Guarded { value, conditions } => {
                inside(value, &[]) || conditions.iter().any(|&c| inside(c, &[]))
            }
            NodeView::Lambda { arity, body } => walk(ctx, body, depth + arity, bound, replaced),
            _ => false,
        }
    }
    walk(ctx, e, 0, &[], replaced)
}
