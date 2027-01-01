//! The generated typed functions: options structs, choices, lazy forms,
//! and each shape of argument and result.

use std::mem::MaybeUninit;

use verin_c::*;

use crate::support::{Session, take_text};

#[test]
fn elementary_constructors_match_mathematical_notation() {
    let session = Session::new();
    let x = session.symbol("x");
    let mut result = 0;
    macro_rules! check {
        ($operation:ident, $notation:literal $(, $argument:expr)?) => {{
            assert_eq!(
                unsafe { $operation(session.ctx, $($argument,)? std::ptr::null(), &mut result) },
                OK,
                "{}",
                session.message(),
            );
            assert_eq!(result, session.parse($notation));
        }};
    }
    check!(verin_log, "log(x)", x);
    check!(verin_sin, "sin(x)", x);
    check!(verin_cos, "cos(x)", x);
    check!(verin_tan, "tan(x)", x);
    check!(verin_sqrt, "x^(1/2)", x);
    check!(verin_pi, "π");
    check!(verin_e, "E");
    check!(verin_i, "(-1)^(1/2)");
}

#[test]
fn options_start_from_their_init_function() {
    let session = Session::new();
    let e = session.parse("x^3");
    let x = session.symbol("x");
    let mut result = 0;
    unsafe {
        let mut options = MaybeUninit::<verin_derivative_options>::uninit();
        verin_derivative_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.order, 1);
        options.order = 2;
        assert_eq!(
            verin_derivative(session.ctx, e, x, &options, &mut result),
            OK
        );
        assert_eq!(result, session.parse("6*x"));
        // NULL options are the defaults.
        assert_eq!(
            verin_derivative(session.ctx, e, x, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.parse("3*x^2"));
        // A program built against an older header passes a shorter struct:
        // the fields it lacks keep their defaults.
        options.size = size_of::<usize>();
        assert_eq!(
            verin_derivative(session.ctx, e, x, &options, &mut result),
            OK
        );
        assert_eq!(result, session.parse("3*x^2"));
    }
}

#[test]
fn choices_are_numbered_constants() {
    let session = Session::new();
    let e = session.parse("x^2");
    let mut options = MaybeUninit::<verin_to_text_options>::uninit();
    let mut text = std::ptr::null_mut();
    let mut length = 0;
    unsafe {
        verin_to_text_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        assert_eq!(options.form, 0, "absent");
        options.form = 2; // VERIN_TO_TEXT_FORM_LATEX
        assert_eq!(
            verin_to_text(session.ctx, e, &options, &mut text, &mut length),
            OK
        );
        assert_eq!(take_text(text, length), "x^{2}");
        options.form = 9;
        assert_eq!(
            verin_to_text(session.ctx, e, &options, &mut text, &mut length),
            USAGE_ERROR
        );
        assert!(text.is_null());
        assert!(
            session.message().contains("VERIN_TO_TEXT_FORM_"),
            "{}",
            session.message()
        );
    }
}

#[test]
fn the_lazy_form_returns_a_pending_value() {
    let session = Session::new();
    let e = session.parse("x^3");
    let x = session.symbol("x");
    let mut pending = 0;
    unsafe {
        assert_eq!(
            verin_derivative_lazy(session.ctx, e, x, std::ptr::null(), &mut pending),
            OK
        );
    }
    assert_eq!(session.text(pending), "3·x²");
}

#[test]
fn integer_arguments_and_results() {
    let session = Session::new();
    let m = session.parse("matrix((1, 2), (3, 4))");
    let mut result = 0;
    unsafe {
        assert_eq!(
            verin_entry(session.ctx, m, 1, 0, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.integer(3));
        let p = session.parse("x^5 + x");
        let x = verin_value_new_expression(session.symbol("x"));
        let mut variables = std::ptr::null_mut();
        verin_value_new_list(&x.cast_const(), 1, &mut variables);
        assert_eq!(
            verin_degree(session.ctx, p, variables, std::ptr::null(), &mut result),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            result,
            session.integer(5),
            "an integer result is an integer expression"
        );
        verin_value_free(x);
        verin_value_free(variables);
    }
}

#[test]
fn list_results_and_mapping_arguments_are_values() {
    let session = Session::new();
    let e = session.parse("x + y");
    unsafe {
        let mut symbols = std::ptr::null_mut();
        assert_eq!(
            verin_free_symbols(session.ctx, e, std::ptr::null(), &mut symbols),
            OK
        );
        assert_eq!(verin_value_list_length(symbols), 2);
        verin_value_free(symbols);

        // substitute(x + y, {x: 2})
        let from = verin_value_new_expression(session.symbol("x"));
        let to = verin_value_new_integer(2);
        let mut pair = std::ptr::null_mut();
        verin_value_new_list([from.cast_const(), to.cast_const()].as_ptr(), 2, &mut pair);
        let mut mapping = std::ptr::null_mut();
        verin_value_new_list(&pair.cast_const(), 1, &mut mapping);
        let mut result = 0;
        assert_eq!(
            verin_substitute(session.ctx, e, mapping, std::ptr::null(), &mut result),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(result, session.parse("y + 2"));
        assert_eq!(
            verin_substitute(
                session.ctx,
                e,
                std::ptr::null(),
                std::ptr::null(),
                &mut result
            ),
            USAGE_ERROR
        );
        for value in [from, to, pair, mapping] {
            verin_value_free(value);
        }
    }
}

#[test]
fn simplify_time_and_memory_budgets_return_an_incomplete_best_form() {
    let session = Session::new();
    let input = session.parse("sin(x)^2 + cos(x)^2");
    let zero = verin_value_new_integer(0);
    let mut result = 0;
    unsafe {
        let mut options = MaybeUninit::<verin_simplify_options>::uninit();
        verin_simplify_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        for key in [c"time", c"memory"] {
            let (mut name, mut pair, mut budget) = (
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            );
            assert_eq!(
                verin_value_new_text(key.as_ptr(), key.to_bytes().len(), &mut name),
                OK
            );
            assert_eq!(
                verin_value_new_list(
                    [name.cast_const(), zero.cast_const()].as_ptr(),
                    2,
                    &mut pair
                ),
                OK
            );
            assert_eq!(verin_value_new_list(&pair.cast_const(), 1, &mut budget), OK);
            options.budget = budget;
            assert_eq!(
                verin_simplify(session.ctx, input, &options, &mut result),
                OK
            );
            let marker = if key == c"time" {
                r#"incomplete("time limit", simplify(sin(x)^2 + cos(x)^2))"#
            } else {
                r#"incomplete("memory limit", simplify(sin(x)^2 + cos(x)^2))"#
            };
            assert_eq!(result, session.parse(marker));
            let (mut complete, mut resumed) = (true, 0);
            assert_eq!(
                verin_is_complete(session.ctx, result, std::ptr::null(), &mut complete),
                OK
            );
            assert!(!complete);
            assert_eq!(
                verin_simplify(session.ctx, result, std::ptr::null(), &mut resumed),
                OK
            );
            assert_eq!(resumed, session.integer(1));
            assert_eq!(verin_evaluate(session.ctx, result, &mut resumed), OK);
            assert_eq!(resumed, session.integer(1));
            for value in [name, pair, budget] {
                verin_value_free(value);
            }
        }
        options.budget = zero;
        assert_eq!(
            verin_simplify(session.ctx, input, &options, &mut result),
            USAGE_ERROR
        );
        verin_value_free(zero);
        assert_eq!(
            verin_simplify(session.ctx, input, std::ptr::null(), &mut result),
            OK
        );
        assert_eq!(result, session.integer(1));
    }
}

#[test]
fn operators_apply_and_compose_through_the_c_api() {
    let session = Session::new();
    let identity = session.parse("(#1 ↦ #1)");
    let f = session.parse("(#1 ↦ #1^2)");
    let (mut operator, mut square, mut output) = (0, 0, 0);
    let mut linear = 0;
    unsafe {
        assert_eq!(
            verin_operator_from_formula(session.ctx, identity, std::ptr::null(), &mut operator),
            OK
        );
        assert_eq!(
            verin_multiply(session.ctx, operator, operator, &mut square),
            OK
        );
        assert_eq!(
            verin_operator_apply(session.ctx, square, f, std::ptr::null(), &mut output),
            OK
        );
        assert_eq!(output, f);
        assert_eq!(
            verin_operator_is_linear(session.ctx, square, std::ptr::null(), &mut linear),
            OK
        );
        assert_eq!(linear, 1);
    }
}

#[test]
fn infinite_series_exposes_coefficients_and_an_optional_general_term_to_c() {
    let session = Session::new();
    let x = session.symbol("x");
    let mut options = MaybeUninit::<verin_series_expansion_options>::uninit();
    let (mut series, mut coefficient, mut term) = (0, 0, 0);
    unsafe {
        verin_series_expansion_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.up_to = session.parse("infinity");
        assert_eq!(
            verin_series_expansion(
                session.ctx,
                session.parse("exp(x)"),
                x,
                &options,
                &mut series
            ),
            OK
        );
        assert_eq!(
            verin_coefficient_of(
                session.ctx,
                series,
                session.parse("x^3"),
                std::ptr::null(),
                &mut coefficient
            ),
            OK
        );
        assert_eq!(coefficient, session.parse("1/6"));
        assert_eq!(
            verin_general_term(session.ctx, series, std::ptr::null(), &mut term),
            OK
        );
        assert_ne!(term, 0);
        assert_eq!(
            verin_series_expansion(
                session.ctx,
                session.parse("tanh(x^2)"),
                x,
                &options,
                &mut series
            ),
            OK
        );
        assert_eq!(
            verin_general_term(session.ctx, series, std::ptr::null(), &mut term),
            OK
        );
        assert_eq!(term, 0);
    }
}

#[test]
fn simplify_report_surfaces_the_result_and_exact_evidence_to_c() {
    let session = Session::new();
    let input = session.parse("sin(x)^2 + cos(x)^2");
    let mut options = MaybeUninit::<verin_simplify_report_options>::uninit();
    let mut report = std::ptr::null_mut();
    unsafe {
        verin_simplify_report_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.minimum_evidence = 1; // VERIN_SIMPLIFY_REPORT_MINIMUM_EVIDENCE_PROVED
        assert_eq!(
            verin_simplify_report(session.ctx, input, &options, &mut report),
            OK
        );
        let mut result = 0;
        assert_eq!(
            verin_value_expression(verin_value_list_item(report, 0), &mut result),
            OK
        );
        assert_eq!(result, session.integer(1));
        let evidence = verin_value_list_item(report, 4);
        let mut name = std::ptr::null_mut();
        let mut len = 0;
        assert_eq!(
            verin_value_text(verin_value_list_item(evidence, 0), &mut name, &mut len),
            OK
        );
        assert_eq!(take_text(name, len), "proved");
        verin_value_free(report);
    }
}

#[test]
#[ignore = "slow: independently checks a growing OSR move through congruence and extraction"]
fn simplify_search_surfaces_the_osr_citation_to_c() {
    let session = Session::new();
    let input = session.parse("sin(2*x)^2+4*sin(x)^4-4*sin(x)^2");
    let mut options = MaybeUninit::<verin_simplify_report_options>::uninit();
    let mut report = std::ptr::null_mut();
    unsafe {
        verin_simplify_report_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        let mut method = std::ptr::null_mut();
        assert_eq!(
            verin_value_new_text(c"trig.matching".as_ptr(), NUL_TERMINATED, &mut method),
            OK
        );
        let mut methods = std::ptr::null_mut();
        assert_eq!(
            verin_value_new_list(&method.cast_const(), 1, &mut methods),
            OK
        );
        verin_value_free(method);
        options.method = methods;
        options.strategy = 3; // VERIN_SIMPLIFY_REPORT_STRATEGY_SEARCH
        options.minimum_evidence = 1; // VERIN_SIMPLIFY_REPORT_MINIMUM_EVIDENCE_PROVED
        assert_eq!(
            verin_simplify_report(session.ctx, input, &options, &mut report),
            OK,
            "{}",
            session.message()
        );
        let mut result = 0;
        assert_eq!(
            verin_value_expression(verin_value_list_item(report, 0), &mut result),
            OK
        );
        assert_eq!(result, session.integer(0));
        let steps = verin_value_list_item(report, 1);
        assert!((0..verin_value_list_length(steps)).any(|i| {
            let step = verin_value_list_item(steps, i);
            let mut accepted = false;
            assert_eq!(
                verin_value_bool(verin_value_list_item(step, 7), &mut accepted),
                OK
            );
            if !accepted {
                return false;
            }
            let mut name = std::ptr::null_mut();
            let mut len = 0;
            assert_eq!(
                verin_value_text(verin_value_list_item(step, 1), &mut name, &mut len),
                OK
            );
            take_text(name, len).contains("OSR.Trigonometry.sinTwoMul_complex")
        }));
        verin_value_free(report);
        verin_value_free(methods);
    }
}

#[test]
fn simplify_components_can_be_selected_from_c() {
    simplify_with_method(c"components", "sqrt(z*conjugate(z))", "abs(z)");
}

#[test]
fn simplify_piecewise_can_be_selected_from_c() {
    simplify_with_method(
        c"piecewise",
        "Piecewise((x, x > 1), otherwise=3) + Piecewise((3, x > 1), otherwise=2)",
        "Piecewise((x + 3, x > 1), otherwise=5)",
    );
}

#[test]
fn simplify_radicals_can_be_selected_from_c() {
    simplify_with_method(c"radicals.denest", "sqrt(3-2*sqrt(2))", "sqrt(2)-1");
    simplify_with_method(c"radicals.rationalize", "1/(1+sqrt(2))", "sqrt(2)-1");
}

#[test]
fn simplify_kronecker_can_be_selected_from_c() {
    simplify_with_method(
        c"kronecker",
        "kronecker_delta(x, y)^4",
        "kronecker_delta(x, y)",
    );
}

#[test]
fn simplify_gamma_can_be_selected_from_c() {
    simplify_with_method(c"gamma.recurrence", "gamma(4/3)/gamma(1/3)", "1/3");
}

#[test]
fn simplify_bessel_can_be_selected_from_c() {
    simplify_with_method(c"bessel", "bessel_j(2,-x)", "bessel_j(2,x)");
}

fn simplify_with_method(method: &std::ffi::CStr, source: &str, expected: &str) {
    let session = Session::new();
    let input = session.parse(source);
    let (mut name, mut methods, mut result) = (std::ptr::null_mut(), std::ptr::null_mut(), 0);
    unsafe {
        assert_eq!(
            verin_value_new_text(method.as_ptr(), method.to_bytes().len(), &mut name),
            OK
        );
        assert_eq!(
            verin_value_new_list(&name.cast_const(), 1, &mut methods),
            OK
        );
        verin_value_free(name);
        let mut options = MaybeUninit::<verin_simplify_options>::uninit();
        verin_simplify_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.method = methods;
        let status = verin_simplify(session.ctx, input, &options, &mut result);
        verin_value_free(methods);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(result, session.parse(expected));
    }
}

#[test]
fn system_and_affine_unit_targets_work_from_c() {
    let session = Session::new();
    let value = session.parse("3 [km]");
    let (mut si, mut output) = (std::ptr::null_mut(), 0);
    unsafe {
        assert_eq!(verin_value_new_text(c"si".as_ptr(), 2, &mut si), OK);
        let status = verin_convert_units(session.ctx, value, si, std::ptr::null(), &mut output);
        verin_value_free(si);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(output, session.parse("3000 [m]"));
        let celsius = session.parse("[celsius]");
        let mut absolute = 0;
        let number = session.integer(20);
        assert_eq!(
            verin_temperature_at(
                session.ctx,
                celsius,
                number,
                std::ptr::null(),
                &mut absolute
            ),
            OK
        );
        let target = verin_value_new_expression(celsius);
        let status =
            verin_convert_units(session.ctx, absolute, target, std::ptr::null(), &mut output);
        verin_value_free(target);
        assert_eq!(status, OK, "{}", session.message());
        assert_eq!(session.text(output), "20 °C");
    }
}

#[test]
fn a_named_unit_system_selects_its_own_gallon() {
    let session = Session::new();
    let quantity = session.parse("3 [imperial.gallon]");
    let mut target = std::ptr::null_mut();
    let mut result = 0;
    unsafe {
        assert_eq!(
            verin_value_new_text(c"imperial".as_ptr(), 8, &mut target),
            OK
        );
        assert_eq!(
            verin_convert_units(session.ctx, quantity, target, std::ptr::null(), &mut result),
            OK,
            "{}",
            session.message(),
        );
        verin_value_free(target);
    }
    assert_eq!(result, quantity);
}

#[test]
fn a_matrix_pattern_does_not_rewrite_scalars() {
    let session = Session::new();
    let matrix = session.parse("matrix((1, 2), (3, 4))");
    let number = session.integer(5);
    let marker = session.integer(7);
    let mut placeholder = 0;
    let mut result = 0;
    unsafe {
        let mut options = MaybeUninit::<verin_pattern_variable_options>::uninit();
        verin_pattern_variable_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.matches = session.parse("matrix");
        assert_eq!(
            verin_pattern_variable(session.ctx, c"a".as_ptr(), 1, &options, &mut placeholder),
            OK
        );
        let item = verin_value_new_expression(placeholder);
        let mut pattern = std::ptr::null_mut();
        assert_eq!(
            verin_value_new_list(&item.cast_const(), 1, &mut pattern),
            OK
        );
        let mut options = MaybeUninit::<verin_replace_matching_options>::uninit();
        verin_replace_matching_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.becomes = marker;
        for (value, expected) in [(matrix, marker), (number, number)] {
            assert_eq!(
                verin_replace_matching(session.ctx, value, pattern, &options, &mut result),
                OK,
                "{}",
                session.message()
            );
            assert_eq!(result, expected);
        }
        verin_value_free(pattern);
        verin_value_free(item);
    }
}

#[test]
fn simplify_applies_an_ordered_custom_rule_set_from_c() {
    let session = Session::new();
    let input = session.parse("sin(x)");
    let output = session.symbol("x");
    unsafe {
        let mut rule = 0;
        assert_eq!(
            verin_rule(session.ctx, input, output, std::ptr::null(), &mut rule),
            OK
        );
        let rule = verin_value_new_expression(rule);
        let mut name = std::ptr::null_mut();
        assert_eq!(verin_value_new_text(c"example".as_ptr(), 7, &mut name), OK);
        let list = |items: &[*const _]| {
            let mut result = std::ptr::null_mut();
            assert_eq!(
                verin_value_new_list(items.as_ptr(), items.len(), &mut result),
                OK
            );
            result
        };
        let rules = list(&[rule]);
        let entry = list(&[name, rules]);
        let methods = list(&[entry]);
        let mut options = MaybeUninit::<verin_simplify_options>::uninit();
        verin_simplify_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.method_custom = methods;
        let mut result = 0;
        assert_eq!(
            verin_simplify(session.ctx, input, &options, &mut result),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(result, output);
        options.checked = true;
        assert_eq!(
            verin_simplify(session.ctx, input, &options, &mut result),
            EVIDENCE_ERROR,
            "{}",
            session.message(),
        );
        for value in [rule, name, rules, entry, methods] {
            verin_value_free(value);
        }
    }
}

fn solve_result(
    session: &Session,
    text: &str,
    names: &[&str],
    domain: Option<&str>,
    modulus: Option<i64>,
) -> u64 {
    let equation = session.parse(text);
    let mut solution = 0;
    unsafe {
        let mut options = MaybeUninit::uninit();
        verin_solve_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        let symbols = names
            .iter()
            .map(|name| verin_value_new_expression(session.symbol(name)).cast_const())
            .collect::<Vec<_>>();
        let mut domain_map = std::ptr::null_mut();
        if let Some(d) = domain {
            let d = verin_value_new_expression(session.parse(d));
            let pairs = symbols
                .iter()
                .map(|&s| {
                    let mut pair = std::ptr::null_mut();
                    let entries = [s, d.cast_const()];
                    assert_eq!(verin_value_new_list(entries.as_ptr(), 2, &mut pair), OK);
                    pair.cast_const()
                })
                .collect::<Vec<_>>();
            assert_eq!(
                verin_value_new_list(pairs.as_ptr(), pairs.len(), &mut domain_map),
                OK
            );
            verin_value_free(d);
            for pair in pairs {
                verin_value_free(pair.cast_mut());
            }
            options.domain = domain_map;
        }
        let mut vars = std::ptr::null_mut();
        assert_eq!(
            verin_value_new_list(symbols.as_ptr(), symbols.len(), &mut vars),
            OK
        );
        for symbol in symbols {
            verin_value_free(symbol.cast_mut());
        }
        let modulus = modulus.map(|m| verin_value_new_integer(m));
        if let Some(m) = modulus {
            options.modulus = m;
        }
        let status = verin_solve(session.ctx, equation, vars, &options, &mut solution);
        verin_value_free(vars);
        if let Some(m) = modulus {
            verin_value_free(m);
        }
        if !domain_map.is_null() {
            verin_value_free(domain_map);
        }
        assert_eq!(status, OK, "{}", session.message());
    }
    solution
}

fn solution_set(session: &Session, solution: u64) -> u64 {
    let mut set = 0;
    assert_eq!(
        unsafe { verin_solution_set(session.ctx, solution, std::ptr::null(), &mut set) },
        OK,
        "{}",
        session.message(),
    );
    set
}

#[test]
fn radical_solve_returns_verified_roots_not_the_whole_projection() {
    let session = Session::new();
    let solution = solve_result(
        &session,
        "sqrt(x) = x - 2 ∧ sqrt(x - 3) = 1",
        &["x"],
        None,
        None,
    );
    assert_eq!(
        solution_set(&session, solution),
        session.parse("FiniteSet(4)")
    );
}

#[test]
fn irrational_sign_chart_keeps_a_closed_cut_as_a_finite_solution() {
    let session = Session::new();
    let solution = solve_result(
        &session,
        "x^2 <= 2 ∧ 2*x^2 >= 4 ∧ x > 0",
        &["x"],
        Some("Reals"),
        None,
    );
    assert_eq!(
        solution_set(&session, solution),
        session.parse("FiniteSet(sqrt(2))")
    );
}

#[test]
fn integer_linear_family_exposes_its_lattice_parameter() {
    let session = Session::new();
    let solution = solve_result(
        &session,
        "4*x + 6*y = 2",
        &["x", "y"],
        Some("Integers"),
        None,
    );
    let mut introduced = std::ptr::null_mut();
    unsafe {
        assert_eq!(
            verin_solution_introduced_symbols(
                session.ctx,
                solution,
                std::ptr::null(),
                &mut introduced
            ),
            OK
        );
        assert_eq!(verin_value_list_length(introduced), 1);
        verin_value_free(introduced);
    }
}

#[test]
fn pell_solution_exposes_an_integer_index() {
    let session = Session::new();
    let result = solve_result(
        &session,
        "x^2 - 2*y^2 = 1",
        &["x", "y"],
        Some("Integers"),
        None,
    );
    let mut symbols = std::ptr::null_mut();
    unsafe {
        assert_eq!(
            verin_solution_introduced_symbols(session.ctx, result, std::ptr::null(), &mut symbols),
            OK
        );
        assert_eq!(verin_value_list_length(symbols), 1);
        verin_value_free(symbols);
    }
}

#[test]
fn linear_congruence_returns_canonical_residues() {
    let session = Session::new();
    let answer = solve_result(&session, "4*x = 8", &["x"], None, Some(12));
    assert_eq!(
        solution_set(&session, answer),
        session.parse("FiniteSet(2,5,8,11)")
    );
}

#[test]
fn the_c_spectrum_preserves_repeated_eigenvalues_and_detects_defectiveness() {
    let session = Session::new();
    let matrix = session.parse("matrix((2,1),(0,2))");
    let mut sequence = 0;
    let mut prefix = std::ptr::null_mut();
    let mut value = 0;
    let options = std::ptr::null();
    unsafe {
        assert_eq!(
            verin_eigenvalues(session.ctx, matrix, options, &mut sequence),
            OK
        );
        assert_eq!(
            verin_sequence_prefix(session.ctx, sequence, 3, std::ptr::null(), &mut prefix),
            OK
        );
        assert_eq!(verin_value_list_length(prefix), 2);
        for index in 0..2 {
            assert_eq!(
                verin_value_expression(verin_value_list_item(prefix, index), &mut value),
                OK
            );
            assert_eq!(value, session.integer(2));
        }
        verin_value_free(prefix);
        assert_eq!(
            verin_decomposition(
                session.ctx,
                matrix,
                1, // VERIN_DECOMPOSITION_KIND_EIGEN
                std::ptr::null(),
                &mut value
            ),
            MATHEMATICAL_ERROR
        );
    }
}

#[test]
fn eigenvalue_prefix_preserves_multiplicity_for_a_symbolic_triangular_matrix() {
    let session = Session::new();
    let matrix = session.parse("matrix((3,x,0),(0,2,x),(0,0,2))");
    let mut sequence = 0;
    let mut prefix = std::ptr::null_mut();
    // SAFETY: output slots and handles are valid for this live context.
    unsafe {
        assert_eq!(
            verin_eigenvalues(session.ctx, matrix, std::ptr::null(), &mut sequence),
            OK
        );
        assert_eq!(
            verin_sequence_prefix(session.ctx, sequence, 5, std::ptr::null(), &mut prefix),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(verin_value_list_length(prefix), 3);
        for (index, expected) in [2, 2, 3].into_iter().enumerate() {
            let mut value = 0;
            assert_eq!(
                verin_value_expression(verin_value_list_item(prefix, index), &mut value),
                OK
            );
            assert_eq!(value, session.integer(expected));
        }
        verin_value_free(prefix);
    }
}

#[test]
fn c_eigenspace_exposes_the_distinct_root_and_its_geometric_multiplicity() {
    let session = Session::new();
    let matrix = session.parse("matrix((2,1),(0,2))");
    let mut sequence = 0;
    let mut prefix = std::ptr::null_mut();
    let (mut space, mut root, mut multiplicity, mut dimension) = (0, 0, 0, 0);
    // SAFETY: output slots and handles are valid for this live context.
    unsafe {
        assert_eq!(
            verin_eigenvectors(session.ctx, matrix, std::ptr::null(), &mut sequence),
            OK,
            "{}",
            session.message(),
        );
        assert_eq!(
            verin_sequence_prefix(session.ctx, sequence, 2, std::ptr::null(), &mut prefix),
            OK,
            "{}",
            session.message(),
        );
        assert_eq!(verin_value_list_length(prefix), 1);
        assert_eq!(
            verin_value_expression(verin_value_list_item(prefix, 0), &mut space),
            OK
        );
        verin_value_free(prefix);
        assert_eq!(
            verin_eigenvalue(session.ctx, space, std::ptr::null(), &mut root),
            OK
        );
        assert_eq!(
            verin_algebraic_multiplicity(session.ctx, space, std::ptr::null(), &mut multiplicity),
            OK
        );
        assert_eq!(
            verin_dimension(session.ctx, space, std::ptr::null(), &mut dimension),
            OK
        );
    }
    assert_eq!(root, session.integer(2));
    assert_eq!(multiplicity, session.integer(2));
    assert_eq!(dimension, session.integer(1));
}

#[test]
fn left_polar_uses_the_gram_matrix_on_the_row_side() {
    let session = Session::new();
    let matrix = session.parse("matrix((0,2,0),(3,0,0))");
    let mut options = MaybeUninit::<verin_decomposition_options>::uninit();
    let mut d = 0;
    let mut p = 0;
    unsafe {
        verin_decomposition_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.side = 2; // VERIN_DECOMPOSITION_SIDE_LEFT
        assert_eq!(
            verin_decomposition(session.ctx, matrix, 12, &options, &mut d), // POLAR
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            verin_decomposition_factor(session.ctx, d, c"P".as_ptr(), 1, std::ptr::null(), &mut p),
            OK
        );
    }
    assert_eq!(p, session.parse("matrix((2,0),(0,3))"));

    #[repr(C)]
    struct PreviousOptions {
        size: usize,
        over: u64,
        pivoting: i32,
        full: *const verin::Value,
        budget: *const CallBudget,
    }
    let budget = CallBudget {
        flags: 0,
        time_nanoseconds: 0,
        memory_bytes: 0,
    };
    let previous = PreviousOptions {
        size: std::mem::size_of::<PreviousOptions>(),
        over: 0,
        pivoting: 0,
        full: std::ptr::null(),
        budget: &budget,
    };
    unsafe {
        assert_eq!(
            verin_decomposition(
                session.ctx,
                matrix,
                12, // POLAR; the absent side defaults to right
                std::ptr::from_ref(&previous).cast(),
                &mut d,
            ),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            verin_decomposition_factor(session.ctx, d, c"P".as_ptr(), 1, std::ptr::null(), &mut p,),
            OK
        );
    }
    assert_eq!(p, session.parse("matrix((3,0,0),(0,2,0),(0,0,0))"));
}

#[test]
fn matrix_invertibility_exposes_all_three_truth_values() {
    let session = Session::new();
    for (value, expected) in [
        ("matrix((1, 2), (3, 4))", 1),
        ("matrix((1, 2), (2, 4))", 0),
        ("matrix((x, 0), (0, 1))", 2),
    ] {
        let matrix = session.parse(value);
        let mut truth = -1;
        assert_eq!(
            unsafe { verin_is_invertible(session.ctx, matrix, std::ptr::null(), &mut truth) },
            OK,
            "{}",
            session.message(),
        );
        assert_eq!(truth, expected);
    }
}

#[test]
fn adjugate_of_a_singular_matrix_stays_in_the_entry_field() {
    let session = Session::new();
    let input = session.parse("matrix((1,2),(3,1))");
    let mut field = 0;
    let mut matrix = 0;
    let mut adjugate = 0;
    let mut product = 0;
    let mut entry = 0;
    // SAFETY: all handles and output slots belong to this live context.
    unsafe {
        assert_eq!(
            verin_finite_field(session.ctx, 5, std::ptr::null(), &mut field),
            OK
        );
        let mut options = MaybeUninit::<verin_matrix_options>::uninit();
        verin_matrix_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.entry_domain = field;
        let rows = verin_value_new_expression(input);
        let status = verin_matrix(session.ctx, rows, &options, &mut matrix);
        verin_value_free(rows);
        assert_eq!(status, OK, "{}", session.message());
        // The determinant is −5, so no inverse exists in the entry field.
        assert_eq!(
            verin_adjugate(session.ctx, matrix, std::ptr::null(), &mut adjugate),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            verin_entry(session.ctx, adjugate, 1, 0, std::ptr::null(), &mut entry),
            OK
        );
        assert_eq!(entry, session.integer(2)); // −3 mod 5
        assert_eq!(
            verin_matrix_multiply(
                session.ctx,
                matrix,
                adjugate,
                std::ptr::null(),
                &mut product
            ),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            verin_entry(session.ctx, product, 0, 0, std::ptr::null(), &mut entry),
            OK
        );
        assert_eq!(entry, session.integer(0)); // 1 + 2·2 is zero in the entry field.
    }
}

#[test]
fn matrix_norm_uses_frobenius_by_default_and_accepts_an_induced_order() {
    let session = Session::new();
    let a = session.parse("matrix((3,), (-4,))");
    let mut value = 0;
    unsafe {
        assert_eq!(
            verin_norm(session.ctx, a, std::ptr::null(), &mut value),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(value, session.integer(5));
        let mut options = MaybeUninit::<verin_norm_options>::uninit();
        verin_norm_options_init(options.as_mut_ptr());
        let mut options = options.assume_init();
        options.p = session.integer(1);
        assert_eq!(
            verin_norm(session.ctx, a, &options, &mut value),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(value, session.integer(7));
    }
}

#[test]
fn the_minimal_polynomial_call_accepts_a_matrix_as_well_as_a_scalar() {
    let session = Session::new();
    let x = session.symbol("x");
    let mut result = 0;
    for (value, expected) in [("matrix((2,0),(0,2))", "x - 2"), ("2^(1/2)", "x^2 - 2")] {
        let value = session.parse(value);
        assert_eq!(
            unsafe {
                verin_minimal_polynomial(session.ctx, value, x, std::ptr::null(), &mut result)
            },
            OK,
            "{}",
            session.message()
        );
        assert_eq!(result, session.parse(expected));
    }
}

#[test]
fn symbolic_scalar_matrices_have_a_linear_minimal_polynomial() {
    let session = Session::new();
    let x = session.symbol("x");
    let matrix = session.parse("matrix((a,0),(0,a))");
    let mut result = 0;
    assert_eq!(
        unsafe { verin_minimal_polynomial(session.ctx, matrix, x, std::ptr::null(), &mut result) },
        OK,
        "{}",
        session.message()
    );
    assert_eq!(result, session.parse("x - a"));
}

#[test]
fn decomposition_kind_is_readable_for_a_parameter_dependent_result() {
    let session = Session::new();
    let matrix = session.parse("matrix((x,0),(0,1))");
    let mut decomposition = 0;
    let mut text = std::ptr::null_mut();
    let mut length = 0;
    // SAFETY: inputs and output slots belong to this live context.
    unsafe {
        assert_eq!(
            verin_decomposition(session.ctx, matrix, 6, std::ptr::null(), &mut decomposition),
            OK,
            "{}",
            session.message(),
        ); // VERIN_DECOMPOSITION_KIND_QR
        assert_eq!(
            verin_decomposition_kind_of(
                session.ctx,
                decomposition,
                std::ptr::null(),
                &mut text,
                &mut length
            ),
            OK,
            "{}",
            session.message(),
        );
    }
    assert_eq!(take_text(text, length), "qr");
}

fn decomposition_solves(kind: i32) {
    let session = Session::new();
    let a = session.parse("matrix((1,3),(3,1))");
    let b = session.parse("matrix((7,),(5,))");
    let expected = session.parse("matrix((1,),(2,))");
    let mut d = 0;
    let mut x = 0;
    // SAFETY: handles and output slots belong to this live context.
    unsafe {
        assert_eq!(
            verin_decomposition(session.ctx, a, kind, std::ptr::null(), &mut d),
            OK,
            "{}",
            session.message()
        );
        assert_eq!(
            verin_decomposition_solve(session.ctx, d, b, std::ptr::null(), &mut x),
            OK,
            "{}",
            session.message()
        );
    }
    assert_eq!(x, expected);
}

#[test]
fn singular_value_solves_use_the_original_system_coordinates() {
    // VERIN_DECOMPOSITION_KIND_SVD
    decomposition_solves(13);
}

#[test]
fn polar_solves_use_the_original_system_coordinates() {
    // VERIN_DECOMPOSITION_KIND_POLAR
    decomposition_solves(12);
}

#[test]
fn diagonalizability_distinguishes_defective_and_undecided_symbolic_matrices() {
    check_diagonalizability([
        ("matrix((x,0),(0,x))", 1),
        ("matrix((x,1),(0,x))", 0),
        ("matrix((x,x),(0,x))", 2),
    ]);
}

#[test]
fn quadratic_diagonalizability_distinguishes_symbolic_root_collisions() {
    check_diagonalizability([
        ("matrix((x,1),(2,x))", 1),
        ("matrix((x+1,1),(-1,x-1))", 0),
        ("matrix((x,1),(x,x))", 2),
    ]);
}

fn check_diagonalizability<const N: usize>(examples: [(&str, i32); N]) {
    let session = Session::new();
    for (matrix, expected) in examples {
        let a = session.parse(matrix);
        let mut result = 0;
        // SAFETY: the handle and output slot belong to this live context.
        assert_eq!(
            unsafe { verin_is_diagonalizable(session.ctx, a, std::ptr::null(), &mut result) },
            OK,
            "{}",
            session.message()
        );
        assert_eq!(result, expected);
    }
}

#[test]
fn exact_number_theory_preserves_wide_inputs_and_factor_exponents_in_c() {
    let session = Session::new();
    let proven = session.parse("618970019642690137449562111");
    let probable = session.parse("18446744073709551629");
    let mut verdict = 0;
    let mut factors = std::ptr::null_mut();
    unsafe {
        assert_eq!(
            verin_is_prime(session.ctx, proven, std::ptr::null(), &mut verdict),
            OK
        );
        assert_eq!(verdict, 1); // VERIN_TRUE
        assert_eq!(
            verin_is_prime(session.ctx, probable, std::ptr::null(), &mut verdict),
            OK
        );
        assert_eq!(verdict, 2); // VERIN_UNKNOWN
        assert_eq!(
            verin_prime_factors(
                session.ctx,
                session.integer(360),
                std::ptr::null(),
                &mut factors
            ),
            OK
        );
        assert_eq!(verin_value_list_length(factors), 3);
        for (index, (prime, exponent)) in [(2, 3), (3, 2), (5, 1)].into_iter().enumerate() {
            let pair = verin_value_list_item(factors, index);
            let mut value = 0;
            assert_eq!(
                verin_value_integer(verin_value_list_item(pair, 0), &mut value),
                OK
            );
            assert_eq!(value, prime);
            assert_eq!(
                verin_value_integer(verin_value_list_item(pair, 1), &mut value),
                OK
            );
            assert_eq!(value, exponent);
        }
        verin_value_free(factors);
    }
}
