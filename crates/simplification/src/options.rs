//! `simplify`'s options: which methods, how hard to look, how much work.

use std::time::Duration;

use verin_kernel::{Budget, CostFunction, Ctx, Error, FunctionId, NodeView, Value};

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
}

/// The parsed options of one call.
#[derive(Clone, Debug, PartialEq)]
pub struct Options {
    /// Indices into [`METHODS`], in registry order (the order they run in).
    pub methods: Vec<usize>,
    pub strategy: Strategy,
    /// Work units; `None` for the default, which grows with the input.
    pub budget: Option<u64>,
    /// Optional wall-clock stop, measured by the enclosing run's clock.
    pub time_budget: Option<Duration>,
    /// Per-function overrides of the default operation-count weights.
    pub weights: Vec<(FunctionId, u64)>,
    pub cost_function: Option<CostFunction>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            methods: (0..METHODS.len()).collect(),
            strategy: Strategy::Passes,
            budget: None,
            time_budget: None,
            weights: Vec::new(),
            cost_function: None,
        }
    }
}

impl Options {
    /// Reads the operation's arguments after the expression: `method`,
    /// `method_exclude`, `strategy`, `budget`, `cost`, each optional (a call with
    /// fewer arguments takes the defaults of the rest).
    pub fn from_arguments(ctx: &Ctx<'_>, arguments: &[Value]) -> Result<Options, Error> {
        let mut options = Options::default();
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
            for name in &names {
                for index in resolve("method", name)? {
                    chosen[index] = true;
                }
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
            for name in &names {
                let removed = resolve("method_exclude", name)?;
                options.methods.retain(|index| !removed.contains(index));
            }
            if !["trig.matching", "trig.fu"]
                .iter()
                .all(|name| options.methods.iter().any(|&i| METHODS[i].name == *name))
            {
                options.methods.retain(|&i| METHODS[i].name != "trig");
            }
            if options.methods.is_empty() {
                return Err(invalid(
                    "method_exclude",
                    "method_exclude removes every selected method: no methods left",
                ));
            }
        }
        if let Some(strategy) = arguments.get(2) {
            options.strategy = match strategy {
                Value::Text(text) if text == "passes" => Strategy::Passes,
                Value::Text(text) if text == "search" => Strategy::Search,
                Value::Nothing => Strategy::Passes,
                Value::Text(text) => {
                    return Err(invalid(
                        "strategy",
                        format!(
                            "simplify has no strategy {text:?}{}; the strategies are passes, search",
                            suggestion(text, &["passes", "search"])
                        ),
                    ));
                }
                _ => return Err(invalid("strategy", "strategy is a name: passes or search")),
            };
        }
        if let Some(budget) = arguments.get(3) {
            match Budget::from_value(ctx, budget, "budget")? {
                None => {}
                Some(Budget::Work(work)) => options.budget = Some(work),
                Some(Budget::Time(time)) => options.time_budget = Some(time),
                Some(Budget::Both { work, time }) => {
                    options.budget = Some(work);
                    options.time_budget = Some(time);
                }
            }
        }
        match arguments.get(4) {
            Some(Value::CostFunction(f)) => options.cost_function = Some(f.clone()),
            other => options.weights = weights(ctx, other)?,
        }
        if arguments.len() > 5 {
            return Err(invalid(
                "expression",
                "simplify takes one expression and the options method, method_exclude, strategy, budget, and cost",
            ));
        }
        Ok(options)
    }

    /// The selected methods' names, in the order they run.
    pub fn method_names(&self) -> Vec<&'static str> {
        self.methods.iter().map(|&i| METHODS[i].name).collect()
    }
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
    if name == "auto" {
        return Ok((0..METHODS.len()).collect());
    }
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
    choices
        .iter()
        .map(|choice| (distance(name, choice), *choice))
        .filter(|&(d, choice)| d <= 2.max(choice.len() / 3))
        .min()
        .map(|(_, choice)| format!(" (did you mean {choice:?}?)"))
        .unwrap_or_default()
}

/// Edit distance between two short names.
fn distance(a: &str, b: &str) -> usize {
    let b: Vec<char> = b.chars().collect();
    let mut row: Vec<usize> = (0..=b.len()).collect();
    for (i, ca) in a.chars().enumerate() {
        let mut previous = row[0];
        row[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let substitution = previous + usize::from(ca != cb);
            previous = row[j + 1];
            row[j + 1] = substitution.min(row[j] + 1).min(row[j + 1] + 1);
        }
    }
    row[b.len()]
}
