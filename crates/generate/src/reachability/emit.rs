use std::fmt::Write as _;

use verin_declarations::{CallStyle, LazyForm, Operation, Type};

use super::{
    fixtures::{self, Input},
    python_path,
};
use crate::{
    c::{
        names as c_names,
        shapes::{self, Argument, Output},
    },
    names,
};

pub(super) struct Call<'a> {
    pub operation: &'a Operation,
    pub arguments: Vec<Input>,
    pub expected: Option<&'static str>,
}

impl Call<'_> {
    pub(super) fn python(&self, out: &mut String) {
        let op = self.operation;
        let name = names::identifier(op);
        let path = python_path(op);
        writeln!(out, "\n\ndef test_call_{name}():").unwrap();
        let mut args = self
            .arguments
            .iter()
            .zip(op.required())
            .map(|(input, p)| {
                if let (Input::List(items), Type::Mapping(..)) = (input, p.kind) {
                    let entries = items
                        .iter()
                        .map(|item| match item {
                            Input::List([k, v]) => {
                                let key = python_input(k);
                                let key = if matches!(k, Input::List(_)) {
                                    format!("tuple({key})")
                                } else {
                                    key
                                };
                                format!("{key}: {}", python_input(v))
                            }
                            _ => unreachable!(),
                        })
                        .collect::<Vec<_>>();
                    format!("{{{}}}", entries.join(", "))
                } else {
                    python_input(input)
                }
            })
            .collect::<Vec<_>>();
        let mut receiver = None;
        let mut parameters = op.required();
        if matches!(
            path.style,
            CallStyle::Method
                | CallStyle::NamedMethod { .. }
                | CallStyle::Callable
                | CallStyle::Property
                | CallStyle::Index
        ) {
            receiver = Some(args.remove(0));
            parameters.next();
        }
        for (value, p) in args.iter_mut().zip(parameters) {
            if p.python_variadic {
                *value = format!("*{value}");
            } else if p.keyword_only
                || op.name == "arctan_xy"
                || (op.name == "polynomial_ring" && p.name == "coefficient_domain")
            {
                *value = format!("{}={value}", p.name);
            }
        }
        if let Some((option, input)) = fixtures::option(op) {
            args.push(format!("{option}={}", python_input(&input)));
        }
        let args = args.join(", ");
        let member = path.member;
        let call = match (path.style, receiver) {
            (CallStyle::Constant { .. }, _) => format!("v.{member}"),
            (CallStyle::ClassConstant { .. }, _) => format!("v.{}.{member}", path.owner),
            (CallStyle::Property, Some(r)) => format!("{r}.{member}"),
            (CallStyle::Callable, Some(r)) => format!("{r}({args})"),
            (CallStyle::Index, Some(r)) => format!("{r}[{args}]"),
            (CallStyle::Method, Some(r)) if op.name.ends_with(".report") => {
                let base = op.name.split('.').next().unwrap();
                format!("{r}.{base}.report({args})")
            }
            (CallStyle::Method | CallStyle::NamedMethod { .. }, Some(r)) => {
                format!("{r}.{member}({args})")
            }
            (CallStyle::Static { .. }, _) => format!("v.{}.{member}({args})", path.owner),
            (CallStyle::Constructor { .. }, _) => format!("v.{}({args})", path.owner),
            _ if path.owner == "verin.special" => format!("v.special.{member}({args})"),
            _ if path.owner == "verin.number_theory" => format!("v.number_theory.{member}({args})"),

            _ => format!("v.{member}({args})"),
        };
        let call = if op.lazy == LazyForm::DeferredByDefault {
            format!("{call}.evaluate()")
        } else {
            call
        };
        if let Some(expected) = self.expected {
            writeln!(out, "    assert {call} == v.Expression.parse({expected:?})").unwrap();
        } else {
            writeln!(out, "    {call}").unwrap();
        }
    }

    pub(super) fn rust(&self, out: &mut String) {
        let op = self.operation;
        let name = names::identifier(op);
        writeln!(out, "\n#[test]\n#[rustfmt::skip]\nfn {name}_reaches_the_public_rust_api() {{\n    with_ctx(|ctx| {{").unwrap();
        let mut args = self
            .arguments
            .iter()
            .zip(op.required())
            .map(|(input, p)| match (input, p.kind) {
                (Input::Text(choice), Type::Choice(_)) => {
                    format!("{}::{}", names::choice_enum(op, p), names::camel(choice))
                }
                _ => rust_input(input, p.kind, false),
            })
            .collect::<Vec<_>>();
        let options = if let Some((field, input)) = fixtures::option(op) {
            format!(
                "{} {{ {}: {}, ..Default::default() }}",
                names::options_struct(op),
                names::rust_parameter(field),
                rust_input(&input, option_kind(op, field), false)
            )
        } else {
            "Default::default()".into()
        };
        // Split arguments over lines whenever the call would not fit rustfmt.
        args.push(options);
        let expr = format!("ctx.{name}({})?", args.join(", "));
        let use_observed = self.expected.is_some() || op.lazy == LazyForm::DeferredByDefault;
        let prefix = if use_observed {
            "let observed = "
        } else {
            "let _ = "
        };
        if 8 + prefix.len() + expr.len() < 100 {
            writeln!(out, "        {prefix}{expr};").unwrap();
        } else {
            writeln!(out, "        {prefix}ctx.{name}(").unwrap();
            for arg in args {
                writeln!(out, "            {arg},").unwrap();
            }
            out.push_str("        )?;\n");
        }
        if op.lazy == LazyForm::DeferredByDefault {
            let prefix = if self.expected.is_some() {
                "let observed"
            } else {
                "let _"
            };
            writeln!(out, "        {prefix} = ctx.force(observed)?;").unwrap();
        }
        if let Some(expected) = self.expected {
            writeln!(
                out,
                "        assert_eq!(observed, ctx.parse({expected:?}, Default::default())?);"
            )
            .unwrap();
        }
        out.push_str("        Ok(())\n    });\n}\n");
    }

    pub(super) fn c(&self, out: &mut String) {
        let op = self.operation;
        let name = c_names::function(op);
        let mut arguments = vec!["ctx".to_owned()];
        out.push_str("{\n");
        let mut values = CValues {
            out,
            owned: Vec::new(),
        };
        for (i, (input, parameter)) in self.arguments.iter().zip(op.required()).enumerate() {
            let var = format!("a{i}");
            match shapes::argument(parameter.kind) {
                Argument::Expression { .. } => arguments.push(c_expr(input)),
                Argument::Bool => {
                    let Input::Bool(value) = input else {
                        unreachable!()
                    };
                    arguments.push(value.to_string());
                }
                Argument::Integer => {
                    if let Input::Integer(value) = input {
                        arguments.push(value.to_string())
                    } else {
                        unreachable!()
                    }
                }
                Argument::Text { .. } => {
                    if let Input::Text(text) = input {
                        arguments.extend([format!("{text:?}"), "VERIN_NUL_TERMINATED".into()]);
                    } else {
                        unreachable!()
                    }
                }
                Argument::Choice { .. } => {
                    let Input::Text(choice) = input else {
                        unreachable!()
                    };
                    arguments.push(c_names::choice_constant(op, parameter, choice));
                }
                Argument::Value { .. } => {
                    values.value(&var, input);
                    arguments.push(var);
                }
                kind => panic!("no C probe for {kind:?}"),
            }
        }
        if let Some((option, input)) = fixtures::option(op) {
            let argument = match shapes::argument(option_kind(op, option)) {
                Argument::Expression { .. } => c_expr(&input),
                Argument::Value { .. } => {
                    values.value("option_value", &input);
                    "option_value".to_owned()
                }
                kind => panic!("no C option probe for {kind:?}"),
            };
            writeln!(
                values.out,
                "    {} options;\n    {}(&options);\n    options.{option} = {};",
                c_names::options_struct(op),
                c_names::options_init(op),
                argument
            )
            .unwrap();
            arguments.push("&options".into());
        } else {
            arguments.push("NULL".into());
        }
        let result = shapes::output(op.result);
        let declaration = match result {
            Output::Expression { .. } => "verin_expression result = VERIN_NO_EXPRESSION;",
            Output::Bool => "bool result = false;",
            Output::Truth => "verin_truth result = VERIN_UNKNOWN;",
            Output::Text => "char* result = NULL;\n    size_t length = 0;",
            Output::Value => "verin_value* result = NULL;",
            Output::Nothing => "",
        };
        if result != Output::Nothing {
            writeln!(values.out, "    {declaration}").unwrap();
            arguments.push("&result".into());
        }
        if result == Output::Text {
            arguments.push("&length".into());
        }
        writeln!(
            values.out,
            "    check_operation_status(ctx, {name}({}), {name:?});",
            arguments.join(", ")
        )
        .unwrap();
        if op.lazy == LazyForm::DeferredByDefault {
            values.out.push_str("    check_operation_status(ctx, verin_evaluate(ctx, result, &result), \"observe deferred result\");\n");
        }
        if let Some(expected) = self.expected {
            // Cross-check the typed and generic entry points on representative
            // expression cases. The other probes exercise the typed ABI.
            let generic: Vec<_> = self
                .arguments
                .iter()
                .enumerate()
                .map(|(i, input)| {
                    let var = format!("g{i}");
                    values.value(&var, input);
                    var
                })
                .collect();
            let (arr, count) = if generic.is_empty() {
                ("NULL", 0)
            } else {
                writeln!(
                    values.out,
                    "    const verin_value* args[] = {{ {} }};",
                    generic.join(", ")
                )
                .unwrap();
                ("args", generic.len())
            };
            writeln!(
                values.out,
                "    check_c_result(ctx, {:?}, {arr}, {count}, result, {expected:?});",
                op.name
            )
            .unwrap();
        }
        match result {
            Output::Text => values.out.push_str("    verin_text_free(result);\n"),
            Output::Value => values.out.push_str("    verin_value_free(result);\n"),
            _ => {}
        }
        for owned in values.owned.iter().rev() {
            writeln!(values.out, "    verin_value_free({owned});").unwrap();
        }
        out.push_str("}\n");
    }
}

fn python_input(input: &Input) -> String {
    match input {
        Input::Expr(source) => format!("v.Expression.parse({source:?})"),
        Input::Integer(value) => value.to_string(),
        Input::Bool(value) => if *value { "True" } else { "False" }.into(),
        Input::Text(text) => format!("{text:?}"),
        Input::List(inputs) => {
            format!(
                "[{}]",
                inputs
                    .iter()
                    .map(python_input)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        Input::Ring => {
            "v.PolynomialRing(\"reachability_ring_x\", coefficient_domain=v.Rationals)[0]".into()
        }
        Input::RingElement => {
            "v.PolynomialRing(\"reachability_ring_x\", coefficient_domain=v.Rationals)[1]".into()
        }
    }
}

fn option_kind(op: &Operation, name: &str) -> Type {
    op.parameters
        .iter()
        .find(|parameter| parameter.name == name)
        .expect("reachability option must be declared")
        .kind
}

fn rust_input(input: &Input, kind: Type, nested: bool) -> String {
    if let Type::Optional(inner) = kind {
        return format!("Some({})", rust_input(input, *inner, true));
    }
    match input {
        Input::Expr(source) => {
            let parse = format!("ctx.parse({source:?}, Default::default())?");
            if matches!(kind, Type::FloatInput | Type::UnitTarget) {
                format!("Value::Expr({parse})")
            } else {
                parse
            }
        }
        Input::Text(text) if matches!(kind, Type::FloatInput | Type::UnitTarget) => {
            format!("Value::Text({text:?}.to_owned())")
        }
        Input::Text(text) if nested => format!("{text:?}.to_owned()"),
        Input::Text(text) => format!("{text:?}"),
        Input::Bool(value) => value.to_string(),
        Input::Integer(value) => format!(
            "{}Integer::from_i64({value})",
            if nested { "" } else { "&" }
        ),
        Input::List(inputs) if kind == Type::ExpressionOrTuple && nested => {
            let items = inputs
                .iter()
                .map(|item| format!("Value::Expr({})", rust_input(item, Type::Expression, true)))
                .collect::<Vec<_>>();
            format!("Value::List(vec![{}])", items.join(", "))
        }
        Input::List(inputs) => {
            let items = match kind {
                Type::List(inner) => inputs
                    .iter()
                    .map(|item| rust_input(item, *inner, true))
                    .collect::<Vec<_>>(),
                Type::ExpressionOrTuple => inputs
                    .iter()
                    .map(|item| rust_input(item, Type::Expression, true))
                    .collect::<Vec<_>>(),
                Type::Mapping(key, value) => inputs
                    .iter()
                    .map(|item| match item {
                        Input::List([k, v]) => format!(
                            "({}, {})",
                            rust_input(k, *key, true),
                            rust_input(v, *value, true)
                        ),
                        _ => unreachable!(),
                    })
                    .collect(),
                _ => unreachable!(),
            };
            format!(
                "{}[{}]",
                if nested { "vec!" } else { "&" },
                items.join(", ")
            )
        }
        Input::Ring => "crate::support::reachability_ring(ctx)?[0]".into(),
        Input::RingElement => "crate::support::reachability_ring(ctx)?[1]".into(),
    }
}

fn c_expr(input: &Input) -> String {
    match input {
        Input::Expr(source) => format!("parse(ctx, {source:?})"),
        Input::Ring => "reachability_ring(ctx, 0)".into(),
        Input::RingElement => "reachability_ring(ctx, 1)".into(),
        _ => unreachable!(),
    }
}

struct CValues<'a> {
    out: &'a mut String,
    owned: Vec<String>,
}

impl CValues<'_> {
    fn value(&mut self, var: &str, input: &Input) {
        let out = &mut self.out;
        match input {
            Input::Expr(_) | Input::Ring | Input::RingElement => {
                writeln!(out,"    verin_value* {var} = verin_value_new_expression({});\n    CHECK({var} != NULL);",c_expr(input)).unwrap();
            }
            Input::Bool(value) => writeln!(out,"    verin_value* {var} = verin_value_new_bool({value});\n    CHECK({var} != NULL);").unwrap(),
            Input::Integer(value) => writeln!(out,"    verin_value* {var} = verin_value_new_integer({value});\n    CHECK({var} != NULL);").unwrap(),
            Input::Text(text) => writeln!(out,"    verin_value* {var} = NULL;\n    CHECK(verin_value_new_text({text:?}, VERIN_NUL_TERMINATED, &{var}) == VERIN_OK);").unwrap(),
            Input::List(items) => {
                let children: Vec<_> = items.iter().enumerate().map(|(i,item)| {
                    let child = format!("{var}_{i}");
                    self.value(&child,item);
                    child
                }).collect();
                writeln!(self.out,"    const verin_value* {var}_items[] = {{ {} }};\n    verin_value* {var} = NULL;\n    CHECK(verin_value_new_list({var}_items, {}, &{var}) == VERIN_OK);",children.join(", "), children.len()).unwrap();
            }
        }
        self.owned.push(var.to_owned());
    }
}
