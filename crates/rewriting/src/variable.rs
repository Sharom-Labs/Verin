//! Pattern variables (placeholders): construction and reading.

use verin_kernel::{BuiltinFunction, Ctx, Error, ErrorKind, Expr, Integer, NodeView};

use crate::functions::{Functions, is_absent};
use crate::names;

/// How to create a placeholder.
#[derive(Clone, Copy, Debug, Default)]
pub struct PatternVariableOptions {
    /// The placeholder matches only pieces provably in this set. `None`
    /// means `Complexes`, as for a symbol, unless `matches` is given; then
    /// it means no domain restriction.
    pub domain: Option<Expr>,
    /// Restricts by head (`sin`) or kind (`matrix`, the function value, for
    /// any matrix-shaped expression).
    pub matches: Option<Expr>,
    /// Proposed (not in the design yet): the value the placeholder takes
    /// when its piece is absent, as Rubi's `a_.` needs. In a sum or product
    /// the placeholder may then match nothing; as an argument of another
    /// function, the call may be missing altogether (`x^n` with `n`
    /// defaulting to 1 matches `x`).
    pub default: Option<Expr>,
}

/// A free placeholder named `name`. It is never registered in the
/// workspace's names: `PatternVariable("a")` and `Symbol("a")` coexist.
pub fn pattern_variable(
    ctx: &Ctx<'_>,
    name: &str,
    options: PatternVariableOptions,
) -> Result<Expr, Error> {
    let functions = Functions::of(ctx)?;
    let name = names::encode(ctx, name)?;
    build(ctx, functions, name, options)
}

/// A placeholder that binds an ordered run of arguments.
pub fn sequence_pattern_variable(
    ctx: &Ctx<'_>,
    name: &str,
    minimum: &Integer,
) -> Result<Expr, Error> {
    if !matches!(minimum.to_i64(), Some(0 | 1)) {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "minimum".into(),
            },
            "use minimum=0 to match an empty run or minimum=1 to require at least one argument",
        ));
    }
    let f = Functions::of(ctx)?.sequence_pattern_variable;
    ctx.construct(
        f,
        &[names::encode(ctx, name)?, ctx.integer(minimum.clone())?],
    )
}

/// Several placeholders at once, from names separated by spaces or commas
/// (`"a b"`), all with the same options.
pub fn pattern_variables(
    ctx: &Ctx<'_>,
    names: &str,
    options: PatternVariableOptions,
) -> Result<Vec<Expr>, Error> {
    let list: Vec<&str> = names
        .split(|c: char| c == ',' || c.is_whitespace())
        .filter(|name| !name.is_empty())
        .collect();
    if list.is_empty() {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "names".into(),
            },
            "give at least one placeholder name, such as \"a b\"",
        ));
    }
    list.into_iter()
        .map(|name| pattern_variable(ctx, name, options))
        .collect()
}

pub(crate) fn build(
    ctx: &Ctx<'_>,
    functions: Functions,
    name: Expr,
    options: PatternVariableOptions,
) -> Result<Expr, Error> {
    let absent = ctx.construct_builtin(BuiltinFunction::Tuple, &[])?;
    let domain = match (options.domain, options.matches) {
        (Some(domain), _) => {
            // Rejects anything that is not a set, as `Symbol(domain=)` does.
            ctx.domain_facts(domain)?;
            domain
        }
        (None, Some(_)) => absent,
        (None, None) => complexes(ctx)?,
    };
    if let Some(matches) = options.matches
        && !matches!(ctx.view(matches)?, NodeView::Function(_))
    {
        return Err(Error::new(
            ErrorKind::InvalidArgument {
                parameter: "matches".into(),
            },
            "matches= takes a function such as sin or a supported kind such as Matrix",
        ));
    }
    ctx.construct(
        functions.pattern_variable,
        &[
            name,
            domain,
            options.matches.unwrap_or(absent),
            options.default.unwrap_or(absent),
        ],
    )
}

fn complexes(ctx: &Ctx<'_>) -> Result<Expr, Error> {
    let function = ctx.registry().function("Complexes").ok_or_else(|| {
        Error::new(
            ErrorKind::Internal,
            "the set Complexes is not registered; register verin-sets",
        )
    })?;
    ctx.construct(function, &[])
}

/// A placeholder node, read back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Placeholder {
    /// The encoded name while free; a `Slot` once bound by a rule.
    pub(crate) name: Expr,
    pub(crate) minimum: Option<u8>,
    pub(crate) domain: Option<Expr>,
    pub(crate) matches: Option<Expr>,
    pub(crate) default: Option<Expr>,
}

impl Placeholder {
    /// The same constraints under another name.
    pub(crate) fn renamed(
        self,
        ctx: &Ctx<'_>,
        functions: Functions,
        name: Expr,
    ) -> Result<Expr, Error> {
        if let Some(minimum) = self.minimum {
            return ctx.construct(
                functions.sequence_pattern_variable,
                &[name, ctx.integer(Integer::from_i64(i64::from(minimum)))?],
            );
        }
        let absent = ctx.construct_builtin(BuiltinFunction::Tuple, &[])?;
        ctx.construct(
            functions.pattern_variable,
            &[
                name,
                self.domain.unwrap_or(absent),
                self.matches.unwrap_or(absent),
                self.default.unwrap_or(absent),
            ],
        )
    }

    /// The slot index, for a placeholder bound by a rule.
    pub(crate) fn slot(self, ctx: &Ctx<'_>) -> Option<u32> {
        match ctx.view(self.name).ok()? {
            NodeView::Slot(index) => Some(index),
            _ => None,
        }
    }
}

/// Reads `e` as a placeholder, or `None` if it is not one.
pub(crate) fn read(ctx: &Ctx<'_>, functions: Functions, e: Expr) -> Option<Placeholder> {
    let NodeView::Call {
        function,
        arguments,
    } = ctx.view(e).ok()?
    else {
        return None;
    };
    if function == functions.sequence_pattern_variable {
        let &[name, minimum] = arguments else {
            return None;
        };
        let NodeView::Integer(minimum) = ctx.view(minimum).ok()? else {
            return None;
        };
        let minimum = match minimum.to_i64()? {
            0 => 0,
            1 => 1,
            _ => return None,
        };
        return Some(Placeholder {
            name,
            minimum: Some(minimum),
            domain: None,
            matches: None,
            default: None,
        });
    }
    if function != functions.pattern_variable {
        return None;
    }
    let [name, domain, matches, default] = *arguments else {
        return None;
    };
    let present = |e: Expr| (!is_absent(ctx, e)).then_some(e);
    Some(Placeholder {
        name,
        minimum: None,
        domain: present(domain),
        matches: present(matches),
        default: present(default),
    })
}

/// The name of a free placeholder, for messages.
pub(crate) fn display_name(ctx: &Ctx<'_>, placeholder: &Placeholder) -> String {
    match placeholder.slot(ctx) {
        Some(index) => format!("#{}", index + 1),
        None => names::decode(ctx, placeholder.name).unwrap_or_else(|| "?".into()),
    }
}

/// The reconstructing spelling of a sequence placeholder, including bound slots.
#[doc(hidden)]
pub fn sequence_spelling(ctx: &Ctx<'_>, e: Expr) -> Option<(String, u8)> {
    let placeholder = read(ctx, Functions::of(ctx).ok()?, e)?;
    let minimum = placeholder.minimum?;
    let name = if let Some(slot) = placeholder.slot(ctx) {
        format!("a{slot}")
    } else {
        names::decode(ctx, placeholder.name)?
    };
    Some((name, minimum))
}
