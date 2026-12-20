use verin_generate::generate;

use crate::support::*;

fn rust(operations: &[&'static verin_declarations::Operation], area: &str) -> String {
    file(
        &generated(operations),
        &format!("crates/api/src/generated/{area}.rs"),
    )
    .to_owned()
}

#[test]
fn operations_are_methods_on_ctx_with_an_options_struct() {
    let _test = verin_test_support::start();
    let printing = rust(&declared(["to_text"]), "printing");
    assert!(printing.contains("pub trait PrintingOperations {"));
    assert!(printing.contains("impl PrintingOperations for Ctx<'_> {"));
    assert!(printing.contains(
        "fn to_text(&self, expression: Expr, options: ToTextOptions) -> Result<String, Error>"
    ));
    assert!(printing.contains("pub struct ToTextOptions {"));
    assert!(printing.contains("pub form: Option<ToTextForm>,"));
    assert!(printing.contains("impl Default for ToTextOptions {"));
}

#[test]
fn operations_without_options_still_take_an_options_struct() {
    let _test = verin_test_support::start();
    let conditions = rust(&declared(["equal_to"]), "conditions");
    assert!(conditions.contains("fn equal_to(&self, expression: Expr, other: Expr, options: EqualToOptions) -> Result<Expr, Error>"));
    assert!(conditions.contains("pub struct EqualToOptions {\n    /// Time and memory caps for this call.\n    pub budget: CallBudget,"));
}

#[test]
fn calls_go_through_a_cached_operation_identifier() {
    let _test = verin_test_support::start();
    let simplification = rust(&declared(["simplify"]), "simplification");
    assert!(
        simplification
            .contains("static SIMPLIFY: OperationCache = OperationCache::new(\"simplify\");")
    );
    assert!(
        simplification
            .contains("self.typed_call(&SIMPLIFY, &[\n            Value::Expr(expression),")
    );
    assert!(simplification.contains("into_expression(\"simplify\", result)"));
}

#[test]
fn choices_become_enums_with_their_exact_names() {
    let _test = verin_test_support::start();
    let printing = rust(&declared(["to_text"]), "printing");
    assert!(printing.contains(
        "pub enum ToTextForm {\n    Pretty,\n    Latex,\n    Code,\n    PrettyAscii,\n}"
    ));
    assert!(printing.contains("ToTextForm::Latex => \"latex\","));
    assert!(printing.contains("\"latex\" => Some(ToTextForm::Latex),"));
}

#[test]
fn lazy_forms_are_methods_on_lazy() {
    let _test = verin_test_support::start();
    let simplification = rust(&declared(["simplify"]), "simplification");
    assert!(simplification.contains("impl Lazy<'_, '_> {"));
    assert!(simplification.contains(
        "pub fn simplify(&self, expression: Expr, options: SimplifyOptions) -> Result<Expr, Error>"
    ));
    assert!(
        simplification
            .contains("lazy_call(self.ctx, &SIMPLIFY, vec![\n            Value::Expr(expression),")
    );
    assert!(!rust(&declared(["to_text"]), "printing").contains("impl Lazy"));
}

#[test]
fn deferred_operations_return_pending_values_by_default() {
    let _test = verin_test_support::start();
    let conditions = rust(&[&DEFERRED], "conditions");
    assert!(
        conditions
            .contains("fn sample_deferred(&self, condition: Expr, options: SampleDeferredOptions)")
    );
    assert!(
        conditions
            .contains("lazy_call(self, &SAMPLE_DEFERRED, vec![Value::Expr(condition)], budget)")
    );
    assert!(conditions.contains("Deferred: returns a pending value"));
}

#[test]
fn arguments_borrow_what_is_not_copy() {
    let _test = verin_test_support::start();
    let algebra = rust(&[&RICH], "algebra");
    assert!(algebra.contains("fn sample_rich(&self, text: &str, variables: &[Expr], flag: bool, options: SampleRichOptions) -> Result<Vec<Expr>, Error>"));
    assert!(algebra.contains("Value::Text(text.to_owned()),"));
    assert!(
        algebra.contains("Value::List(variables.iter().map(|item| Value::Expr(*item)).collect()),")
    );
    assert!(algebra.contains("Value::Bool(flag),"));
}

#[test]
fn options_are_owned_and_spell_out_their_defaults() {
    let _test = verin_test_support::start();
    let algebra = rust(&[&RICH], "algebra");
    assert!(algebra.contains("pub method: SampleRichMethod,"));
    assert!(algebra.contains("pub names: Option<Vec<String>>,"));
    assert!(algebra.contains("method: SampleRichMethod::Fast,"));
    assert!(algebra.contains("CarefulSearch,"));
    assert!(algebra.contains("limit: None,"));
    assert!(algebra.contains("label: String::from(\"plain\"),"));
    assert!(
        algebra
            .contains("let SampleRichOptions { method, limit, names, label, budget } = options;")
    );
}

#[test]
fn list_results_convert_each_item() {
    let _test = verin_test_support::start();
    let algebra = rust(&[&RICH], "algebra");
    assert!(algebra.contains("into_list(\"sample.rich\", result)?.into_iter().map(|item| into_expression(\"sample.rich\", item)).collect()"));
}

#[test]
fn the_module_file_lists_areas_and_their_operation_names() {
    let _test = verin_test_support::start();
    let operations = declared(["simplify", "equal_to", "not_equal_to", "assume"]);
    let module = file(&generated(&operations), "crates/api/src/generated/mod.rs").to_owned();
    assert!(module.contains("mod simplification;"));
    assert!(module.contains("pub use simplification::*;"));
    assert!(module.contains("    simplification::OPERATION_NAMES,"));
    let conditions = rust(&operations, "conditions");
    assert!(conditions.contains("pub(crate) const OPERATION_NAMES: &[&str] = &[\"equal_to\", "));
    assert!(conditions.contains(", \"assume\"];"));
}

#[test]
fn each_area_lists_its_parameter_types_for_bindings() {
    let _test = verin_test_support::start();
    let algebra = rust(&[&RICH], "algebra");
    assert!(algebra.contains(
        "crate::OperationSignature { name: \"sample.rich\", parameters: &[crate::ParameterType::Text, crate::ParameterType::List(&crate::ParameterType::Expression), crate::ParameterType::Bool"
    ));
    let module = file(
        &generate(&[&RICH]).unwrap(),
        "crates/api/src/generated/mod.rs",
    )
    .to_owned();
    assert!(module.contains("    algebra::OPERATION_SIGNATURES,"));
}
