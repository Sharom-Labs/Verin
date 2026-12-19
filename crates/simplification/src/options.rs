//! `simplify`'s options: which methods, how hard to look, optional time and memory stops.

use std::time::Duration;

use verin_kernel::{
    Budget as LegacyBudget, CostFunction, Ctx, Error, Expr, FunctionId, NodeView, Value,
};

use crate::invalid;
use crate::methods::{FAMILIES, METHODS};

/// How hard to look (`strategy=`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// Bottom-up sweeps until nothing shrinks: idempotent.
    Passes,
    /// The passes, then a bounded search through rewrites that first grow
    /// the expression; never larger, not idempotent.
    Search,
    /// Run a small set of complementary rewrite orders with bounded beams.
    Portfolio,
}

/// A named, per-call rewrite method, after dispatch argument conversion.
#[derive(Clone, Debug, PartialEq)]
pub struct CustomEntry {
    pub(crate) name: String,
    pub(crate) method: Custom,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Custom {
    Rules(Vec<Expr>),
    Callable(CostFunction),
}

/// The parsed options of one call.
#[derive(Clone, Debug, PartialEq)]
pub struct Options {
    /// Indices into [`METHODS`], in registry order (the order they run in).
    pub methods: Vec<usize>,
    pub strategy: Strategy,
    /// Tracked engine memory in bytes; `None` for no operation-local cap.
    pub memory_budget: Option<u64>,
    /// Optional wall-clock stop, measured by the enclosing run's clock.
    pub time_budget: Option<Duration>,
    /// Per-function overrides of the default operation-count weights.
    pub weights: Vec<(FunctionId, u64)>,
    pub cost_function: Option<CostFunction>,
    pub custom: Vec<CustomEntry>,
    pub checked: bool,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            methods: (0..METHODS.len()).collect(),
            strategy: Strategy::Passes,
            memory_budget: None,
            time_budget: None,
            weights: Vec::new(),
            cost_function: None,
            custom: Vec::new(),
            checked: false,
        }
    }
}

impl Options {
    /// Reads the operation's arguments after the expression: `method`,
    /// `method_exclude`, `strategy`, `budget`, `cost`, `method_custom`, and
    /// `checked`; omitted trailing arguments use their defaults.
    pub fn from_arguments(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Options, Error> {
        let mut options = Options::default();
        let custom = custom_methods(arguments.get(5))?;
        let mut selected = vec![true; custom.len()];
        if let Some(method) = arguments.first()
            && let Some(names) = names("method", method)?
        {
            if names.is_empty() {
                return Err(invalid(
                    "method",
                    "an empty selection of methods selects nothing; leave `method` out to use every method",
                ));
            }
            let mut chosen = vec![false; METHODS.len()];
            selected.fill(false);
            for name in &names {
                select("method", name, &mut chosen, &custom, &mut selected, true)?;
            }
            if ["trig.matching", "trig.fu"].iter().all(|name| {
                METHODS
                    .iter()
                    .enumerate()
                    .any(|(i, m)| m.name == *name && chosen[i])
            }) {
                for (i, method) in METHODS.iter().enumerate() {
                    if method.name == "trig" {
                        chosen[i] = true;
                    }
                }
            }
            options.methods = (0..METHODS.len()).filter(|&i| chosen[i]).collect();
        }
        if let Some(exclude) = arguments.get(1)
            && let Some(names) = names("method_exclude", exclude)?
        {
            let mut chosen: Vec<_> = (0..METHODS.len())
                .map(|i| options.methods.contains(&i))
                .collect();
            for name in &names {
                select(
                    "method_exclude",
                    name,
                    &mut chosen,
                    &custom,
                    &mut selected,
                    false,
                )?;
            }
            options.methods.retain(|&i| chosen[i]);
            if !["trig.matching", "trig.fu"]
                .iter()
                .all(|name| options.methods.iter().any(|&i| METHODS[i].name == *name))
            {
                options.methods.retain(|&i| METHODS[i].name != "trig");
            }
        }
        options.custom = custom
            .into_iter()
            .zip(selected)
            .filter_map(|(m, selected)| selected.then_some(m))
            .collect();
        if options.methods.is_empty() && options.custom.is_empty() {
            return Err(invalid(
                "method_exclude",
                "no simplification methods left after selection and exclusion",
            ));
        }
        if let Some(strategy) = arguments.get(2) {
            options.strategy = match strategy {
                Value::Text(text) if text == "passes" => Strategy::Passes,
                Value::Text(text) if text == "search" => Strategy::Search,
                Value::Text(text) if text == "portfolio" => Strategy::Portfolio,
                Value::Nothing => Strategy::Passes,
                Value::Text(text) => {
                    return Err(invalid(
                        "strategy",
                        format!(
                            "simplify has no strategy {text:?}{}; the strategies are passes, portfolio, search",
                            suggestion(text, &["passes", "portfolio", "search"])
                        ),
                    ));
                }
                _ => {
                    return Err(invalid(
                        "strategy",
                        "strategy is a name: passes, portfolio, or search",
                    ));
                }
            };
        }
        if let Some(budget) = arguments.get(3) {
            (options.time_budget, options.memory_budget) = budget_limits(ctx, budget)?;
        }
        match arguments.get(4) {
            Some(Value::CostFunction(f)) => options.cost_function = Some(f.clone()),
            other => options.weights = weights(ctx, other)?,
        }
        options.checked = match arguments.get(6) {
            None | Some(Value::Bool(false)) => false,
            Some(Value::Bool(true)) => true,
            _ => return Err(invalid("checked", "checked takes a boolean")),
        };
        if arguments.len() > 7 {
            return Err(invalid(
                "expression",
                "simplify takes one expression and the options method, method_exclude, strategy, budget, cost, method_custom, and checked",
            ));
        }
        Ok(options)
    }

    /// The selected methods' names, in the order they run.
    pub fn method_names(&self) -> Vec<&'static str> {
        self.methods.iter().map(|&i| METHODS[i].name).collect()
    }
}

fn budget_limits(ctx: &Ctx<'_>, value: &Value) -> Result<(Option<Duration>, Option<u64>), Error> {
    let malformed = || {
        invalid(
            "budget",
            "budget takes a nonnegative duration or a mapping of time and memory limits (memory in bytes)",
        )
    };
    let time = |value: &Value| {
        let entry = Value::List(vec![Value::List(vec![
            Value::Text("time".to_owned()),
            value.clone(),
        ])]);
        match LegacyBudget::from_value(ctx, &entry, "budget").map_err(|_| malformed())? {
            Some(LegacyBudget::Time(time)) => Ok(time),
            _ => Err(malformed()),
        }
    };
    let Value::List(items) = value else {
        return if matches!(value, Value::Nothing) {
            Ok((None, None))
        } else {
            Err(malformed())
        };
    };
    if matches!(items.first(), Some(Value::Text(_))) {
        return Ok((Some(time(value)?), None));
    }
    let mut duration = None;
    let mut memory = None;
    for entry in items {
        let Value::List(pair) = entry else {
            return Err(malformed());
        };
        match pair.as_slice() {
            [Value::Text(key), value] if key == "time" && duration.is_none() => {
                duration = Some(time(value)?);
            }
            [Value::Text(key), Value::Integer(n)] if key == "memory" && memory.is_none() => {
                memory = Some(
                    n.to_i128()
                        .and_then(|n| u64::try_from(n).ok())
                        .ok_or_else(malformed)?,
                );
            }
            _ => return Err(malformed()),
        }
    }
    if duration.is_none() && memory.is_none() {
        return Err(malformed());
    }
    Ok((duration, memory))
}

fn custom_methods(value: Option<&Value>) -> Result<Vec<CustomEntry>, Error> {
    let malformed = || {
        invalid(
            "method_custom",
            "method_custom maps names to ordered rule sets or callables",
        )
    };
    let pairs = match value {
        None | Some(Value::Nothing) => return Ok(Vec::new()),
        Some(Value::List(items)) => items,
        _ => return Err(malformed()),
    };
    let mut entries = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let Value::List(pair) = pair else {
            return Err(malformed());
        };
        let [Value::Text(name), value] = pair.as_slice() else {
            return Err(malformed());
        };
        if name
            .split('.')
            .any(|word| word.trim() != word || word.is_empty())
        {
            return Err(invalid(
                "method_custom",
                "custom method names need nonempty, dot-separated parts",
            ));
        }
        let method = match value {
            Value::List(rules) => Custom::Rules(
                rules
                    .iter()
                    .map(|rule| match rule {
                        Value::Expr(rule) => Ok(*rule),
                        _ => Err(malformed()),
                    })
                    .collect::<Result<_, _>>()?,
            ),
            Value::CostFunction(f) => Custom::Callable(f.clone()),
            _ => return Err(malformed()),
        };
        entries.push(CustomEntry {
            name: format!("custom.{name}"),
            method,
        });
    }
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    if entries.windows(2).any(|pair| pair[0].name == pair[1].name) {
        return Err(invalid(
            "method_custom",
            "a custom method name must be unique",
        ));
    }
    Ok(entries)
}

fn select(
    parameter: &str,
    name: &str,
    builtins: &mut [bool],
    custom: &[CustomEntry],
    selected: &mut [bool],
    include: bool,
) -> Result<(), Error> {
    if name == "auto" || name == "all" {
        builtins.fill(include);
        if name == "auto" && include {
            selected.fill(true);
        }
        return Ok(());
    }
    if name == "custom" {
        selected.fill(include);
        return Ok(());
    }
    if name.starts_with("custom.") {
        let mut found = false;
        for (entry, selected) in custom.iter().zip(selected) {
            if entry.name == name
                || entry
                    .name
                    .strip_prefix(name)
                    .is_some_and(|suffix| suffix.starts_with('.'))
            {
                *selected = include;
                found = true;
            }
        }
        if found {
            return Ok(());
        }
        let choices: Vec<_> = custom.iter().map(|entry| entry.name.as_str()).collect();
        return Err(invalid(
            parameter,
            format!(
                "simplify has no method {name:?}{}",
                suggestion(name, &choices)
            ),
        ));
    }
    for i in resolve(parameter, name)? {
        builtins[i] = include;
    }
    Ok(())
}

fn weights(ctx: &Ctx<'_>, cost: Option<&Value>) -> Result<Vec<(FunctionId, u64)>, Error> {
    let malformed = || {
        invalid(
            "cost",
            "cost takes a mapping from functions to nonnegative integer weights",
        )
    };
    let pairs = match cost {
        None | Some(Value::Nothing) => return Ok(Vec::new()),
        Some(Value::List(pairs)) => pairs,
        _ => return Err(malformed()),
    };
    let mut weights = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let Value::List(pair) = pair else {
            return Err(malformed());
        };
        let [Value::Expr(key), Value::Integer(weight)] = pair.as_slice() else {
            return Err(malformed());
        };
        let NodeView::Function(f) = ctx.view(*key)? else {
            return Err(malformed());
        };
        let Some(weight) = weight.to_i128().and_then(|n| u64::try_from(n).ok()) else {
            return Err(malformed());
        };
        if weights.iter().any(|&(old, _)| old == f) {
            return Err(invalid("cost", "give each function at most one weight"));
        }
        weights.push((f, weight));
    }
    Ok(weights)
}

/// A selection: absent, one name, or a list of names. A string is one name.
fn names(parameter: &str, value: &Value) -> Result<Option<Vec<String>>, Error> {
    match value {
        Value::Nothing => Ok(None),
        Value::Text(text) => Ok(Some(vec![text.clone()])),
        Value::List(items) => items
            .iter()
            .map(|item| match item {
                Value::Text(text) => Ok(text.clone()),
                _ => Err(invalid(
                    parameter,
                    format!("{parameter} takes method names, such as [\"trig\", \"logs\"]"),
                )),
            })
            .collect::<Result<Vec<_>, Error>>()
            .map(Some),
        _ => Err(invalid(
            parameter,
            format!(
                "{parameter} takes a method name or a list of names, such as [\"trig\", \"logs\"]"
            ),
        )),
    }
}

/// The methods a name selects: `"auto"` every built-in method, a family
/// every method in it, a dotted name one.
fn resolve(parameter: &str, name: &str) -> Result<Vec<usize>, Error> {
    let selected: Vec<usize> = METHODS
        .iter()
        .enumerate()
        .filter(|(_, method)| method.name == name || method.family == name)
        .map(|(index, _)| index)
        .collect();
    if !selected.is_empty() {
        return Ok(selected);
    }
    let mut valid: Vec<&str> = vec!["auto"];
    for family in FAMILIES {
        valid.push(family);
    }
    for method in METHODS {
        if !valid.contains(&method.name) {
            valid.push(method.name);
        }
    }
    Err(invalid(
        parameter,
        format!(
            "simplify has no method {name:?}{}; the methods are {}",
            suggestion(name, &valid),
            valid.join(", ")
        ),
    ))
}

/// ` (did you mean "x"?)` for the closest choice, when one is close.
fn suggestion(name: &str, choices: &[&str]) -> String {
    let query: Vec<_> = name.chars().collect();
    let longest = choices.iter().map(|choice| choice.len()).max().unwrap_or(0);
    let mut row = vec![0; longest + 1];
    choices
        .iter()
        .filter_map(|&choice| {
            let width = choice.chars().count();
            let bound = 2.max(choice.len() / 3);
            if query.len().abs_diff(width) > bound {
                return None;
            }
            let d = distance(&query, choice, &mut row[..=width]);
            (d <= bound).then_some((d, choice))
        })
        .min()
        .map(|(_, choice)| format!(" (did you mean {choice:?}?)"))
        .unwrap_or_default()
}

/// Edit distance between two short names, reusing the row across choices.
fn distance(a: &[char], b: &str, row: &mut [usize]) -> usize {
    for (i, cell) in row.iter_mut().enumerate() {
        *cell = i;
    }
    for (i, &ca) in a.iter().enumerate() {
        let mut previous = row[0];
        row[0] = i + 1;
        for (j, cb) in b.chars().enumerate() {
            let substitution = previous + usize::from(ca != cb);
            previous = row[j + 1];
            row[j + 1] = substitution.min(row[j] + 1).min(row[j + 1] + 1);
        }
    }
    row[row.len() - 1]
}
