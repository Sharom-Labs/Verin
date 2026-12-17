use cedar_declarations::*;
use cedar_generate::generate;

use crate::support::*;

fn header(operations: &[&'static Operation], area: &str) -> String {
    file(
        &generate(operations).unwrap(),
        &format!("crates/c/include/cedar/{area}.h"),
    )
    .to_owned()
}

fn rust(operations: &[&'static Operation], area: &str) -> String {
    file(
        &generate(operations).unwrap(),
        &format!("crates/c/src/generated/{area}.rs"),
    )
    .to_owned()
}

#[test]
fn each_operation_is_a_typed_function_with_an_options_struct() {
    let printing = header(&seed(), "printing");
    assert!(printing.contains("cedar_status cedar_to_text(cedar_context* ctx, cedar_expression expression, const cedar_to_text_options* options, char** result, size_t* result_length);"));
    assert!(printing.contains("typedef struct cedar_to_text_options {\n    size_t size;"));
    assert!(printing.contains("void cedar_to_text_options_init(cedar_to_text_options* options);"));
    let parsing = header(&seed(), "parsing");
    assert!(parsing.contains("const char* text, size_t text_length,"));
    assert!(
        parsing.contains(
            "    bool hold; /* Keeps the expression exactly as written. Default: false. */"
        )
    );
}

#[test]
fn choices_are_constants_from_one_and_absent_is_zero() {
    let printing = header(&seed(), "printing");
    assert!(printing.contains("typedef int32_t cedar_to_text_form;"));
    assert!(printing.contains("#define CEDAR_TO_TEXT_FORM_ABSENT 0\n#define CEDAR_TO_TEXT_FORM_PRETTY 1\n#define CEDAR_TO_TEXT_FORM_LATEX 2\n#define CEDAR_TO_TEXT_FORM_CODE 3"));
    assert!(rust(&seed(), "printing").contains("2 => Ok(Some(ToTextForm::Latex)),"));
}

#[test]
fn lazy_forms_return_an_expression() {
    let simplification = header(&seed(), "simplification");
    assert!(simplification.contains("cedar_status cedar_simplify_lazy(cedar_context* ctx, cedar_expression expression, const cedar_simplify_options* options, cedar_expression* result);"));
    assert!(rust(&seed(), "simplification").contains("ctx.lazy().simplify(expression, options)"));
}

#[test]
fn every_shape_of_argument_and_result() {
    let algebra = header(&[&RICH], "algebra");
    assert!(algebra.contains("cedar_status cedar_sample_rich(cedar_context* ctx, const char* text, size_t text_length, const cedar_value* variables, bool flag, const cedar_sample_rich_options* options, cedar_value** result);"), "{algebra}");
    assert!(algebra.contains("    cedar_sample_rich_method method; /* The method. Default: CEDAR_SAMPLE_RICH_METHOD_FAST. */"));
    assert!(algebra.contains("    cedar_expression limit; /* A limit. Default: absent. CEDAR_NO_EXPRESSION when absent. */"));
    assert!(
        algebra.contains(
            "    const cedar_value* names; /* Names. Default: absent. NULL when absent. */"
        )
    );
    assert!(algebra.contains(
        "    const char* label; /* A label. Default: \"plain\". */\n    size_t label_length;"
    ));
    let code = rust(&[&RICH], "algebra");
    assert!(
        code.contains("Ok(ctx.sample_rich(text, &variables, flag, options)?.into_value())"),
        "{code}"
    );
    assert!(code.contains("label: c\"plain\".as_ptr(),"));
}

#[test]
fn every_operation_is_described_for_the_generic_entry_point() {
    let printing = rust(&seed(), "printing");
    assert!(printing.contains("ParameterInfo { name: c\"form\", kind: c\"optional[choice[pretty, latex, code]]\", default: Some(DefaultValue::Nothing) },"));
    assert!(printing.contains("result: c\"text\","));
    let module = file(&generate(&seed()).unwrap(), "crates/c/src/generated/mod.rs").to_owned();
    assert!(module.contains("    printing::OPERATIONS,"));
}

#[test]
fn the_header_includes_each_area_after_the_core() {
    let files = generate(&seed()).unwrap();
    let cedar = file(&files, "crates/c/include/cedar.h");
    let core = cedar.find("cedar_status cedar_operation_call(").unwrap();
    let printing = cedar.find("#include \"cedar/printing.h\"").unwrap();
    assert!(core < printing);
    assert!(
        !cedar.contains("cedar/algebra.h"),
        "areas without operations are not included"
    );
}

#[test]
fn names_c_reserves_get_a_suffix() {
    const DEFAULTED: Operation = Operation {
        parameters: &[
            Parameter::required("expression", Type::Expression, "The input."),
            Parameter::option(
                "default",
                Type::Optional(&Type::Expression),
                DefaultValue::Nothing,
                "A default.",
            ),
        ],
        ..EXTRA
    };
    let simplification = header(&[&DEFAULTED], "simplification");
    assert!(simplification.contains("    cedar_expression default_value;"));
    let code = rust(&[&DEFAULTED], "simplification");
    assert!(
        code.contains(
            "offset_of!(cedar_sample_rewrite_options, default_value)) { chosen.default = "
        )
    );
}

#[test]
fn c_names_must_not_collide_with_the_core() {
    let problems = generate(&[&Operation {
        name: "integer_from_text",
        ..EXTRA
    }])
    .unwrap_err();
    assert!(
        problems[0].message.contains("`cedar_integer_from_text`"),
        "{problems:?}"
    );
}
