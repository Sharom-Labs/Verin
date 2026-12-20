use verin_declarations::*;
use verin_generate::generate;

use crate::support::*;

fn header(operations: &[&'static Operation], area: &str) -> String {
    file(
        &generated(operations),
        &format!("crates/c/include/verin/{area}.h"),
    )
    .to_owned()
}

fn rust(operations: &[&'static Operation], area: &str) -> String {
    file(
        &generated(operations),
        &format!("crates/c/src/generated/{area}.rs"),
    )
    .to_owned()
}

#[test]
fn each_operation_is_a_typed_function_with_an_options_struct() {
    let _test = verin_test_support::start();
    let printing = header(&declared(["to_text"]), "printing");
    assert!(printing.contains("verin_status verin_to_text(verin_context* ctx, verin_expression expression, const verin_to_text_options* options, char** result, size_t* result_length);"));
    assert!(printing.contains("typedef struct verin_to_text_options {\n    size_t size;"));
    assert!(printing.contains("void verin_to_text_options_init(verin_to_text_options* options);"));
    let parsing = header(&declared(["parse"]), "parsing");
    assert!(parsing.contains("const char* text, size_t text_length,"));
    assert!(
        parsing.contains(
            "    bool hold; /* Keeps the expression exactly as written. Default: false. */"
        )
    );
}

#[test]
fn choices_are_constants_from_one_and_absent_is_zero() {
    let _test = verin_test_support::start();
    let printing = header(&declared(["to_text"]), "printing");
    assert!(printing.contains("typedef int32_t verin_to_text_form;"));
    assert!(printing.contains("#define VERIN_TO_TEXT_FORM_ABSENT 0\n#define VERIN_TO_TEXT_FORM_PRETTY 1\n#define VERIN_TO_TEXT_FORM_LATEX 2\n#define VERIN_TO_TEXT_FORM_CODE 3"));
    assert!(rust(&declared(["to_text"]), "printing").contains("2 => Ok(Some(ToTextForm::Latex)),"));
}

#[test]
fn lazy_forms_return_an_expression() {
    let _test = verin_test_support::start();
    let simplification = header(&declared(["simplify"]), "simplification");
    assert!(simplification.contains("verin_status verin_simplify_lazy(verin_context* ctx, verin_expression expression, const verin_simplify_options* options, verin_expression* result);"));
    assert!(
        rust(&declared(["simplify"]), "simplification")
            .contains("ctx.lazy().simplify(expression, options)")
    );
}

#[test]
fn every_shape_of_argument_and_result() {
    let _test = verin_test_support::start();
    let algebra = header(&[&RICH], "algebra");
    assert!(algebra.contains("verin_status verin_sample_rich(verin_context* ctx, const char* text, size_t text_length, const verin_value* variables, bool flag, const verin_sample_rich_options* options, verin_value** result);"), "{algebra}");
    assert!(algebra.contains("    verin_sample_rich_method method; /* The method. Default: VERIN_SAMPLE_RICH_METHOD_FAST. */"));
    assert!(algebra.contains("    verin_expression limit; /* A limit. Default: absent. VERIN_NO_EXPRESSION when absent. */"));
    assert!(
        algebra.contains(
            "    const verin_value* names; /* Names. Default: absent. NULL when absent. */"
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
    let _test = verin_test_support::start();
    let printing = rust(&declared(["to_text"]), "printing");
    assert!(printing.contains("ParameterInfo { name: c\"form\", kind: c\"optional[choice[pretty, latex, code, pretty_ascii]]\", default: Some(DefaultValue::Nothing) },"));
    assert!(printing.contains("result: c\"text\","));
    let module = file(
        &generated(&declared(["to_text"])),
        "crates/c/src/generated/mod.rs",
    )
    .to_owned();
    assert!(module.contains("    printing::OPERATIONS,"));
}

#[test]
fn the_header_includes_each_area_after_the_core() {
    let _test = verin_test_support::start();
    let files = generated(&declared(["to_text", "parse"]));
    let verin = file(&files, "crates/c/include/verin.h");
    let core = verin.find("verin_status verin_operation_call(").unwrap();
    let printing = verin.find("#include \"verin/printing.h\"").unwrap();
    assert!(core < printing);
    assert!(
        !verin.contains("verin/algebra.h"),
        "areas without operations are not included"
    );
}

#[test]
fn names_c_reserves_get_a_suffix() {
    let _test = verin_test_support::start();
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
    assert!(simplification.contains("    verin_expression default_value;"));
    let code = rust(&[&DEFAULTED], "simplification");
    assert!(
        code.contains(
            "offset_of!(verin_sample_rewrite_options, default_value)) { chosen.default = "
        )
    );
}

#[test]
fn c_names_must_not_collide_with_the_core() {
    let _test = verin_test_support::start();
    let problems = generate(&[&Operation {
        name: "integer_from_text",
        ..EXTRA
    }])
    .unwrap_err();
    assert!(
        problems[0].message.contains("`verin_integer_from_text`"),
        "{problems:?}"
    );
}
