use verin_declarations::*;

const VALID: Operation = Operation {
    name: "sample",
    area: Area::Algebra,
    style: CallStyle::Method,
    parameters: &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::keyword("flag", Type::Bool, DefaultValue::Bool(false), "A flag."),
    ],
    result: Type::Expression,
    lazy: LazyForm::Yes,
    cacheable: true,
    claim: Claim::Kind {
        kind: "equivalence",
        statement: "The result equals `expression`.",
    },
    certificate: Certification::Kind {
        kind: "rewrite_chain",
        checker: "rewrite_chain",
    },
    documentation: "Does nothing in particular.",
};

/// The problems `operation` alone has.
fn problems(operation: Operation) -> Vec<String> {
    validate(&[&operation])
        .into_iter()
        .map(|problem| problem.message)
        .collect()
}

fn assert_rejected(operation: Operation, fragment: &str) {
    let problems = problems(operation);
    assert!(
        problems.iter().any(|message| message.contains(fragment)),
        "expected a problem mentioning {fragment:?}, got {problems:#?}"
    );
}

#[test]
fn a_valid_declaration_has_no_problems() {
    let _test = verin_test_support::start();
    assert_eq!(problems(VALID), Vec::<String>::new());
}

#[test]
fn names_are_unique() {
    let _test = verin_test_support::start();
    let problems = validate(&[&VALID, &VALID]);
    assert_eq!(problems.len(), 1);
    assert_eq!(problems[0].operation, "sample");
    assert!(problems[0].message.contains("twice"));
}

#[test]
fn names_are_snake_case_words_with_optional_dotted_prefixes() {
    let _test = verin_test_support::start();
    assert!(
        problems(Operation {
            name: "lean.install",
            ..VALID
        })
        .is_empty()
    );
    assert_rejected(
        Operation {
            name: "Simplify",
            ..VALID
        },
        "snake-case",
    );
    assert_rejected(
        Operation {
            name: "equal__to",
            ..VALID
        },
        "snake-case",
    );
    assert_rejected(
        Operation {
            name: "lean.",
            ..VALID
        },
        "snake-case",
    );
}

#[test]
fn names_are_not_reserved_words() {
    let _test = verin_test_support::start();
    assert_rejected(
        Operation {
            name: "type",
            ..VALID
        },
        "reserved",
    );
    assert_rejected(
        Operation {
            name: "lambda",
            ..VALID
        },
        "reserved",
    );
}

#[test]
fn documentation_is_one_line_ending_with_a_period() {
    let _test = verin_test_support::start();
    assert_rejected(
        Operation {
            documentation: "",
            ..VALID
        },
        "empty",
    );
    assert_rejected(
        Operation {
            documentation: "No period",
            ..VALID
        },
        "period",
    );
    assert_rejected(
        Operation {
            documentation: "Two.\nLines.",
            ..VALID
        },
        "one line",
    );
}

#[test]
fn every_answer_is_checkable_or_says_why_not() {
    let _test = verin_test_support::start();
    let unexplained = Operation {
        claim: Claim::None { reason: "" },
        certificate: Certification::None {
            reason: "No claim.",
        },
        ..VALID
    };
    assert_rejected(unexplained, "reason for no claim is empty");
    let uncertified = Operation {
        certificate: Certification::None { reason: " " },
        ..VALID
    };
    assert_rejected(uncertified, "reason for no certificate is empty");
}

#[test]
fn an_operation_without_a_claim_has_no_certificate() {
    let _test = verin_test_support::start();
    let operation = Operation {
        claim: Claim::None {
            reason: "Nothing to claim.",
        },
        ..VALID
    };
    assert_rejected(operation, "nothing to certify");
}

#[test]
fn required_parameters_come_before_options() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::keyword("flag", Type::Bool, DefaultValue::Bool(false), "A flag."),
        Parameter::required("expression", Type::Expression, "The input."),
    ];
    assert_rejected(
        Operation {
            parameters: PARAMETERS,
            style: CallStyle::Function,
            ..VALID
        },
        "comes after an option",
    );
}

#[test]
fn parameters_are_unique_snake_case_and_not_reserved() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::required("expression", Type::Expression, "The input again."),
        Parameter::required("Other", Type::Expression, "Badly named."),
        Parameter::required("options", Type::Expression, "Used by the generated code."),
    ];
    let problems = problems(Operation {
        parameters: PARAMETERS,
        ..VALID
    });
    assert!(
        problems
            .iter()
            .any(|message| message.contains("declared twice"))
    );
    assert!(
        problems
            .iter()
            .any(|message| message.contains("`Other` must be snake-case"))
    );
    assert!(
        problems
            .iter()
            .any(|message| message.contains("`options` is a reserved word"))
    );
}

#[test]
fn defaults_fit_their_parameter() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::option(
            "form",
            Type::Choice(&["pretty", "latex"]),
            DefaultValue::Choice("plain"),
            "A form.",
        ),
    ];
    assert_rejected(
        Operation {
            parameters: PARAMETERS,
            ..VALID
        },
        "does not fit",
    );
}

#[test]
fn choices_are_unique_snake_case_names() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::option(
            "form",
            Type::Choice(&["pretty", "pretty", "LaTeX"]),
            DefaultValue::Choice("pretty"),
            "A form.",
        ),
    ];
    let problems = problems(Operation {
        parameters: PARAMETERS,
        ..VALID
    });
    assert!(
        problems
            .iter()
            .any(|message| message.contains("listed twice"))
    );
    assert!(
        problems
            .iter()
            .any(|message| message.contains("`LaTeX` must be snake-case"))
    );
}

#[test]
fn methods_are_called_on_an_expression() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[Parameter::required("text", Type::Text, "Some text.")];
    assert_rejected(
        Operation {
            parameters: PARAMETERS,
            ..VALID
        },
        "first parameter must be a required expression",
    );
    assert!(
        problems(Operation {
            parameters: PARAMETERS,
            style: CallStyle::Function,
            ..VALID
        })
        .is_empty()
    );
}

#[test]
fn static_methods_live_on_expression_classes() {
    let _test = verin_test_support::start();
    assert_rejected(
        Operation {
            style: CallStyle::Static { on: Type::Text },
            ..VALID
        },
        "static methods",
    );
}

#[test]
fn only_expression_results_have_lazy_forms() {
    let _test = verin_test_support::start();
    assert_rejected(
        Operation {
            result: Type::Text,
            ..VALID
        },
        "lazy form",
    );
    assert!(
        problems(Operation {
            result: Type::Text,
            lazy: LazyForm::No,
            cacheable: false,
            ..VALID
        })
        .is_empty()
    );
}

#[test]
fn nothing_is_only_a_result() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::required("nothing", Type::Nothing, "Nothing."),
    ];
    assert_rejected(
        Operation {
            parameters: PARAMETERS,
            ..VALID
        },
        "only a result type",
    );
    assert!(
        problems(Operation {
            result: Type::Nothing,
            lazy: LazyForm::No,
            cacheable: false,
            ..VALID
        })
        .is_empty()
    );
}

#[test]
fn nested_optionals_are_rejected() {
    let _test = verin_test_support::start();
    let result = Type::Optional(&Type::Optional(&Type::Expression));
    assert_rejected(
        Operation {
            result,
            lazy: LazyForm::No,
            cacheable: false,
            ..VALID
        },
        "optional",
    );
}

#[test]
fn a_required_keyword_parameter_needs_no_default() {
    let _test = verin_test_support::start();
    const PARAMETERS: &[Parameter] = &[
        Parameter::required("expression", Type::Expression, "The input."),
        Parameter::required_keyword("becomes", Type::Expression, "The replacement."),
    ];
    assert!(
        problems(Operation {
            parameters: PARAMETERS,
            ..VALID
        })
        .is_empty()
    );
}

#[test]
fn cacheable_operations_return_something() {
    let _test = verin_test_support::start();
    assert_rejected(
        Operation {
            result: Type::Nothing,
            lazy: LazyForm::No,
            cacheable: true,
            ..VALID
        },
        "no result to cache",
    );
}
