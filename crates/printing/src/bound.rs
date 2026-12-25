//! A lexical binder's presentation uses the caller's names, unless doing
//! so after a substitution would capture a free symbol.

use verin_kernel::{BuiltinFunction as B, Ctx, Error, Expr, IdSet, NodeView, SymbolOptions};
use verin_rewriting::binder;

pub(crate) enum View<'w> {
    Fold {
        head: &'w str,
        body: Expr,
        indices: Expr,
        over: Expr,
    },
    Outcome {
        problem: Expr,
        evidence: &'w [Expr],
    },
}

pub(crate) fn view<'w>(ctx: &Ctx<'w>, e: Expr) -> Result<Option<View<'w>>, Error> {
    let Some((value, names)) = binder::names(ctx, e)? else {
        return Ok(None);
    };
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(value)?
    else {
        return Ok(None);
    };
    let head = ctx
        .registry()
        .function_descriptor(function)
        .expect("registered binder")
        .name
        .as_str();
    if head == "no_limit"
        && let [problem, evidence @ ..] = arguments
    {
        return Ok(Some(View::Outcome {
            problem: binder::with_names(ctx, *problem, names)?,
            evidence,
        }));
    }
    if !matches!(head, "sum" | "product" | "integral") {
        return Ok(None);
    }
    let [lambda, over, ..] = arguments else {
        return Ok(None);
    };
    let NodeView::Lambda { arity, body } = ctx.view(*lambda)? else {
        return Ok(None);
    };
    if arity as usize != names.len() {
        return Ok(None);
    }
    let symbols = displayed_names(ctx, body, names)?;
    let body = binder::instantiate(ctx, *lambda, &symbols)?;
    let indices = match symbols.as_slice() {
        [only] => *only,
        _ => ctx.construct_builtin(B::Tuple, &symbols)?,
    };
    Ok(Some(View::Fold {
        head,
        body,
        indices,
        over: *over,
    }))
}

fn displayed_names(ctx: &Ctx<'_>, body: Expr, names: &[Expr]) -> Result<Vec<Expr>, Error> {
    let mut occupied = IdSet::default();
    let mut seen = IdSet::default();
    let mut stack = vec![body];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len().is_multiple_of(256) {
            ctx.check()?;
        }
        if let Some((value, _)) = binder::names(ctx, e)? {
            stack.push(value);
            continue;
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                occupied.insert(id);
            }
            NodeView::Call { arguments, .. } => stack.extend_from_slice(arguments),
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Lambda { body, .. } => stack.push(body),
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            _ => {}
        }
    }
    names.iter().map(|&symbol| {
        let NodeView::Symbol(id) = ctx.view(symbol)? else { unreachable!("validated names") };
        if !occupied.contains(&id) { return Ok(symbol); }
        let definition = ctx.symbol_definition(id)?;
        let decorations = definition.decorations.clone();
        let mut name = format!("{}_bound", definition.name);
        while ctx.existing_symbol(&name, &decorations).is_some_and(|s| {
            matches!(ctx.view(s), Ok(NodeView::Symbol(id)) if occupied.contains(&id) || ctx.symbol_definition(id).is_ok_and(|d| d.domain != definition.domain)) || names.contains(&s)
        }) || ctx.registry().function(&name).is_some() {
            ctx.check()?;
            name.push('_');
        }
        let shown = ctx.symbol(&name, SymbolOptions { decorations, domain: definition.domain })?;
        if let NodeView::Symbol(id) = ctx.view(shown)? { occupied.insert(id); }
        Ok(shown)
    }).collect()
}

/// Reuse one free-name scan across all lexical binders in a printout.
/// Keeping visible names outside the immediate binder reserved also avoids
/// confusing a dummy root variable with the surrounding expression's x.
pub(crate) struct Scope<'w> {
    root: Expr,
    visits: std::cell::Cell<u32>,
    names: std::cell::RefCell<Option<Names<'w>>>,
}

struct Names<'w> {
    reserved: std::collections::HashSet<&'w str>,
    available: Vec<String>,
    next: usize,
}

impl<'w> Scope<'w> {
    pub(crate) fn new(root: Expr) -> Self {
        Self {
            root,
            visits: Default::default(),
            names: Default::default(),
        }
    }

    // A DAG can print exponentially many occurrences of one small node.
    // Count visits, not distinct handles or bytes (some layouts buffer).
    #[inline]
    pub(crate) fn visit(&self, ctx: &Ctx<'_>) -> Result<(), Error> {
        let visits = self.visits.get().wrapping_add(1);
        self.visits.set(visits);
        if visits.is_multiple_of(256) {
            ctx.check()?;
        }
        Ok(())
    }

    pub(crate) fn fresh(
        &self,
        ctx: &Ctx<'w>,
        arity: u32,
        enclosing: &[String],
    ) -> Result<Vec<String>, Error> {
        if arity == 0 {
            return Ok(Vec::new());
        }
        // Every enclosing slot was allocated by this scope. Reversing a
        // parameter group for slot lookup does not change the set: it is
        // always the first `enclosing.len()` available names. Generate that
        // sequence once, rather than searching the entire prefix per binder.
        let mut names = self.names.borrow_mut();
        if names.is_none() {
            *names = Some(Names {
                reserved: occupied(ctx, self.root)?,
                available: Vec::new(),
                next: 0,
            });
        }
        let names = names.as_mut().expect("names collected");
        let end = enclosing.len() + arity as usize;
        while names.available.len() < end {
            let candidate = match names.next {
                i @ 0..=3 => ["t", "u", "v", "w"][i].to_owned(),
                i => format!("t{}", i - 3),
            };
            names.next += 1;
            if !names.reserved.contains(candidate.as_str())
                && ctx.registry().function(&candidate).is_none()
            {
                names.available.push(candidate);
            }
        }
        Ok(names.available[enclosing.len()..end].to_vec())
    }
}

fn occupied<'w>(ctx: &Ctx<'w>, root: Expr) -> Result<std::collections::HashSet<&'w str>, Error> {
    let mut occupied = std::collections::HashSet::new();
    let mut seen = IdSet::default();
    let mut stack = vec![root];
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        if seen.len().is_multiple_of(256) {
            ctx.check()?;
        }
        match ctx.view(e)? {
            NodeView::Symbol(id) => {
                occupied.insert(ctx.symbol_definition(id)?.name);
            }
            NodeView::Function(id) => {
                if let Some(d) = ctx.registry().function_descriptor(id) {
                    occupied.insert(&d.name);
                }
            }
            NodeView::Call {
                function,
                arguments,
            } => {
                if let Some(d) = ctx.registry().function_descriptor(function) {
                    occupied.insert(&d.name);
                }
                stack.extend_from_slice(arguments);
            }
            NodeView::Apply { head, arguments } => {
                stack.push(head);
                stack.extend_from_slice(arguments);
            }
            NodeView::Guarded { value, conditions } => {
                stack.push(value);
                stack.extend_from_slice(conditions);
            }
            NodeView::Lambda { body, .. } | NodeView::Operator { formula: body, .. } => {
                stack.push(body)
            }
            _ => {}
        }
    }
    Ok(occupied)
}
