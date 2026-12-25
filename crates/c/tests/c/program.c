/* A C program using the C API end to end: create, parse, operate, print,
 * errors, options, the generic entry point, serialized values, and freeing
 * everything. Compiled and run by program.rs; prints "ok" on success. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "verin.h"

static int failures = 0;

#define CHECK(condition)                                                    \
    do {                                                                    \
        if (!(condition)) {                                                 \
            fprintf(stderr, "%s:%d: check failed: %s\n", __FILE__, __LINE__, \
                    #condition);                                            \
            failures++;                                                     \
        }                                                                   \
    } while (0)

/* Typed printing and parsing. See docs/design/printing-and-parsing.md. */
static void printing_example(verin_context* ctx) {
    verin_expression original = VERIN_NO_EXPRESSION, rebuilt = VERIN_NO_EXPRESSION;
    char* text = NULL;
    size_t length = 0;
    CHECK(verin_parse(ctx, "x/2", VERIN_NUL_TERMINATED, NULL, &original) == VERIN_OK);
    CHECK(verin_to_text(ctx, original, NULL, &text, &length) == VERIN_OK);
    if (text != NULL) {
        CHECK(verin_parse(ctx, text, length, NULL, &rebuilt) == VERIN_OK);
        CHECK(original == rebuilt);
    }
    verin_text_free(text);

    verin_to_text_options options;
    verin_to_text_options_init(&options);
    options.form = VERIN_TO_TEXT_FORM_PRETTY;
    text = NULL;
    CHECK(verin_to_text(ctx, original, &options, &text, &length) == VERIN_OK);
    CHECK(text != NULL && strcmp(text, "x\n─\n2") == 0 && length == strlen(text));
    verin_text_free(text);

    options.form = VERIN_TO_TEXT_FORM_PRETTY_ASCII;
    text = NULL;
    CHECK(verin_to_text(ctx, original, &options, &text, &length) == VERIN_OK);
    CHECK(text != NULL && strcmp(text, "x\n-\n2") == 0 && length == strlen(text));
    verin_text_free(text);

    options.form = VERIN_TO_TEXT_FORM_LATEX;
    text = NULL;
    CHECK(verin_to_text(ctx, original, &options, &text, &length) == VERIN_OK);
    CHECK(text != NULL && strcmp(text, "\\frac{x}{2}") == 0 && length == strlen(text));
    verin_text_free(text);
}

/* Prints an expression and checks the text. */
static void check_text(verin_context* ctx, verin_expression e, const char* expected) {
    char* text = NULL;
    size_t length = 0;
    CHECK(verin_to_text(ctx, e, NULL, &text, &length) == VERIN_OK);
    if (text != NULL) {
        CHECK(strlen(text) == length);
        if (strcmp(text, expected) != 0) {
            fprintf(stderr, "printed '%s', expected '%s'\n", text, expected);
            failures++;
        }
    }
    verin_text_free(text);
}

static verin_expression parse(verin_context* ctx, const char* text) {
    verin_expression result = VERIN_NO_EXPRESSION;
    CHECK(verin_parse(ctx, text, VERIN_NUL_TERMINATED, NULL, &result) == VERIN_OK);
    return result;
}

/* Each generated reference must link against the shared library. The
 * volatile store keeps the linker references even in optimized builds. */
static void (*volatile reachable_symbol)(void);
#define CHECK_C_SYMBOL(function) reachable_symbol = (void (*)(void))(function)

static void check_c_result(verin_context* ctx, const char* name,
                           const verin_value* const* args, size_t count,
                           verin_expression typed, const char* expected) {
    verin_value* value = NULL;
    verin_expression generic = VERIN_NO_EXPRESSION;
    verin_status status = verin_operation_call(ctx, name, VERIN_NUL_TERMINATED, args, count, &value);
    if (status != VERIN_OK) {
        fprintf(stderr, "%s (generic): %s\n", name, verin_error_message(verin_context_error(ctx), NULL));
        ++failures;
        return;
    }
    CHECK(verin_value_expression(value, &generic) == VERIN_OK);
    if (typed != generic || generic != parse(ctx, expected)) {
        fprintf(stderr, "%s: typed, generic, and expected values disagree\n", name);
        ++failures;
    }
    verin_value_free(value);
}

/* Polynomial results through the typed ABI, including the list
 * boundary and an exact decision that must be allowed to return false. */
static void polynomial_example(verin_context* ctx) {
    verin_expression x = parse(ctx, "x"), y = parse(ctx, "y");
    verin_expression left = parse(ctx, "x^2 - 1"), right = parse(ctx, "x^2 - 2*x + 1");
    verin_expression gcd = VERIN_NO_EXPRESSION, resultant = VERIN_NO_EXPRESSION;
    verin_value* left_arg = verin_value_new_expression(left);
    verin_value* right_arg = verin_value_new_expression(right);
    const verin_value* gcd_args[] = { left_arg, right_arg };
    CHECK(verin_gcd(ctx, left, right, NULL, &gcd) == VERIN_OK);
    check_c_result(ctx, "gcd", gcd_args, 2, gcd, "x - 1");
    verin_value_free(left_arg);
    verin_value_free(right_arg);

    CHECK(verin_resultant(ctx, parse(ctx, "x^2 - y"), parse(ctx, "x - 3"), x,
                          NULL, &resultant) == VERIN_OK);
    CHECK(resultant == parse(ctx, "9 - y"));

    verin_value* x_arg = verin_value_new_expression(x);
    verin_value* y_arg = verin_value_new_expression(y);
    const verin_value* coordinates[] = { x_arg, y_arg };
    verin_value *variables = NULL, *generators = NULL, *basis = NULL;
    CHECK(verin_value_new_list(coordinates, 2, &variables) == VERIN_OK);
    verin_value* curve = verin_value_new_expression(parse(ctx, "y - x^2"));
    verin_value* line = verin_value_new_expression(parse(ctx, "x - 1"));
    const verin_value* equations[] = { curve, line };
    CHECK(verin_value_new_list(equations, 2, &generators) == VERIN_OK);
    CHECK(verin_groebner_basis(ctx, generators, variables, NULL, &basis) == VERIN_OK);
    CHECK(verin_value_list_length(basis) == 2);
    verin_expression element = VERIN_NO_EXPRESSION;
    CHECK(verin_value_expression(verin_value_list_item(basis, 0), &element) == VERIN_OK);
    CHECK(element == parse(ctx, "x - 1"));
    CHECK(verin_value_expression(verin_value_list_item(basis, 1), &element) == VERIN_OK);
    CHECK(element == parse(ctx, "y - 1"));

    verin_expression remainder = VERIN_NO_EXPRESSION;
    CHECK(verin_reduce(ctx, parse(ctx, "x^2 + y"), basis, variables, NULL, &remainder) == VERIN_OK);
    CHECK(remainder == parse(ctx, "2"));
    bool member = false;
    CHECK(verin_is_in_ideal(ctx, element, generators, variables, NULL, &member) == VERIN_OK);
    CHECK(member);
    CHECK(verin_is_in_ideal(ctx, y, generators, variables, NULL, &member) == VERIN_OK);
    CHECK(!member);

    verin_value_free(basis);
    verin_value_free(generators);
    verin_value_free(variables);
    verin_value_free(curve);
    verin_value_free(line);
    verin_value_free(x_arg);
    verin_value_free(y_arg);
}

/* A span is an expression handle, and its basis contains Vectors. */
static void matrix_subspace_example(verin_context* ctx) {
    verin_expression a = parse(ctx, "matrix((1,2,3),(2,4,6))");
    verin_expression row = VERIN_NO_EXPRESSION, column = VERIN_NO_EXPRESSION;
    CHECK(verin_row(ctx, a, 1, NULL, &row) == VERIN_OK);
    CHECK(row == parse(ctx, "Vector(2,4,6)"));
    CHECK(verin_column(ctx, a, 0, NULL, &column) == VERIN_OK);
    CHECK(column == parse(ctx, "Vector(1,2)"));

    verin_expression space = VERIN_NO_EXPRESSION, dimension = VERIN_NO_EXPRESSION;
    CHECK(verin_column_space(ctx, a, NULL, &space) == VERIN_OK);
    CHECK(verin_dimension(ctx, space, NULL, &dimension) == VERIN_OK);
    CHECK(dimension == parse(ctx, "1"));
    verin_value* basis = NULL;
    CHECK(verin_basis(ctx, space, NULL, &basis) == VERIN_OK);
    CHECK(verin_value_list_length(basis) == 1);
    verin_expression v = VERIN_NO_EXPRESSION;
    CHECK(verin_value_expression(verin_value_list_item(basis, 0), &v) == VERIN_OK);
    CHECK(v == column);
    verin_value_free(basis);
}

static void check_operation_status(verin_context* ctx, verin_status status, const char* name) {
    if (status != VERIN_OK) {
        fprintf(stderr, "%s: %s\n", name, verin_error_message(verin_context_error(ctx), NULL));
        ++failures;
    }
}

/* A scoped ring and its generator must be created together. */
static verin_expression reachability_ring(verin_context* ctx, size_t index) {
    verin_value *name = NULL, *pair = NULL;
    verin_expression result = VERIN_NO_EXPRESSION;
    CHECK(verin_value_new_text("reachability_ring_x", VERIN_NUL_TERMINATED, &name) == VERIN_OK);
    CHECK(verin_polynomial_ring(ctx, name, parse(ctx, "Rationals"), NULL, &pair) == VERIN_OK);
    CHECK(verin_value_expression(verin_value_list_item(pair, index), &result) == VERIN_OK);
    verin_value_free(pair);
    verin_value_free(name);
    return result;
}

static void operation_reachability(verin_context* ctx) {
#include "reachability/all.inc"
}

static void generic_pattern_match(verin_context* ctx) {
    verin_pattern_variable_options options;
    verin_pattern_variable_options_init(&options);
    options.matches = parse(ctx, "sin");
    verin_expression typed = VERIN_NO_EXPRESSION, generic = VERIN_NO_EXPRESSION;
    CHECK(verin_pattern_variable(ctx, "a", 1, &options, &typed) == VERIN_OK);
    verin_value *name = NULL, *domain = verin_value_new_nothing();
    verin_value *match = verin_value_new_expression(options.matches), *result = NULL;
    CHECK(verin_value_new_text("a", 1, &name) == VERIN_OK);
    const verin_value* args[] = { name, domain, match };
    CHECK(verin_operation_call(ctx, "pattern_variable", VERIN_NUL_TERMINATED, args, 3, &result) == VERIN_OK);
    CHECK(verin_value_expression(result, &generic) == VERIN_OK && generic == typed);
    verin_value_free(result);
    verin_value_free(name);
    verin_value_free(domain);
    verin_value_free(match);
}

static void nested_list_limit(void) {
    verin_value *item = verin_value_new_integer(42);
    for (int i = 0; i < 256; ++i) {
        verin_value *list = NULL;
        CHECK(verin_value_new_list((const verin_value*[]){item}, 1, &list) == VERIN_OK);
        verin_value_free(item);
        item = list;
    }
    verin_value *result = item;
    CHECK(verin_value_new_list((const verin_value*[]){item}, 1, &result) == VERIN_USAGE_ERROR);
    CHECK(result == NULL);
    verin_value_free(item);
}

int main(void) {
    nested_list_limit();
    CHECK(verin_abi_version() == VERIN_ABI_VERSION);
    CHECK(strlen(verin_version()) > 0);
    verin_use_cache(false);

    verin_workspace* workspace = NULL;
    verin_context* ctx = NULL;
    CHECK(verin_workspace_new(&workspace) == VERIN_OK);
    CHECK(verin_context_new(workspace, &ctx) == VERIN_OK);

    operation_reachability(ctx);
    generic_pattern_match(ctx);
    printing_example(ctx);
    polynomial_example(ctx);
    matrix_subspace_example(ctx);

    /* Build x + 2 and print it. */
    verin_expression x, two, sum;
    CHECK(verin_symbol(ctx, "x", 1, NULL, &x) == VERIN_OK);
    CHECK(verin_integer(ctx, 2, &two) == VERIN_OK);
    CHECK(verin_add(ctx, x, two, &sum) == VERIN_OK);
    check_text(ctx, sum, "x + 2");
    CHECK(sum == parse(ctx, "2 + x")); /* equal expressions, equal handles */

    /* A distribution limit retains a valid value without claiming completion. */
    verin_expression piecewise_product = parse(ctx, "Piecewise((2,x=0),otherwise=3)^Piecewise((3,x=1),otherwise=2)");
    verin_distribute_piecewise_options distribution;
    verin_distribute_piecewise_options_init(&distribution);
    verin_value* branch_limit = verin_value_new_integer(1);
    distribution.maximum_branches = branch_limit;
    verin_expression distributed;
    bool distribution_complete;
    CHECK(verin_distribute_piecewise(ctx, piecewise_product, &distribution, &distributed) == VERIN_OK);
    CHECK(verin_is_complete(ctx, distributed, NULL, &distribution_complete) == VERIN_OK && !distribution_complete);
    verin_value_free(branch_limit);
    CHECK(verin_distribute_piecewise(ctx, distributed, NULL, &distributed) == VERIN_OK);
    CHECK(verin_is_complete(ctx, distributed, NULL, &distribution_complete) == VERIN_OK && distribution_complete);

    /* The C path shares the method and restriction contract. */
    verin_solve_options solve_options;
    verin_solve_options_init(&solve_options);
    verin_value *lu = NULL, *inverse_method = NULL;
    CHECK(verin_value_new_text("lu", 2, &lu) == VERIN_OK);
    CHECK(verin_value_new_text("inverse", 7, &inverse_method) == VERIN_OK);
    const verin_value* method_names[] = {inverse_method, lu};
    verin_value* methods = NULL;
    CHECK(verin_value_new_list(method_names, 2, &methods) == VERIN_OK);
    solve_options.method = methods;
    verin_value *unknown = verin_value_new_expression(x), *unknowns = NULL, *answers = NULL;
    const verin_value *variables[] = {unknown};
    CHECK(verin_value_new_list(variables, 1, &unknowns) == VERIN_OK);
    verin_expression answer, explicit_answer, root;
    CHECK(verin_solve(ctx, sum, unknowns, &solve_options, &answer) == VERIN_OK);
    CHECK(verin_explicit(ctx, answer, NULL, &explicit_answer) == VERIN_OK);
    CHECK(verin_solution_values(ctx, explicit_answer, NULL, &answers) == VERIN_OK);
    CHECK(verin_value_list_length(answers) == 1);
    CHECK(verin_value_expression(verin_value_list_item(verin_value_list_item(answers, 0), 0), &root) == VERIN_OK);
    check_text(ctx, root, "-2");
    verin_value_free(answers);
    verin_expression positive_set;
    CHECK(verin_construct(ctx, "PositiveReals", VERIN_NUL_TERMINATED, NULL, 0, &positive_set) == VERIN_OK);
    verin_value *positive = verin_value_new_expression(positive_set), *binding = NULL, *domains = NULL;
    const verin_value *domain_entries[] = {unknown, positive};
    CHECK(verin_value_new_list(domain_entries, 2, &binding) == VERIN_OK);
    const verin_value *bindings[] = {binding};
    CHECK(verin_value_new_list(bindings, 1, &domains) == VERIN_OK);
    solve_options.domain = domains;
    CHECK(verin_solve(ctx, sum, unknowns, &solve_options, &answer) == VERIN_OK);
    verin_value_free(methods);
    verin_value_free(lu);
    verin_value_free(inverse_method);
    CHECK(verin_solution_values(ctx, answer, NULL, &answers) == VERIN_OK);
    CHECK(verin_value_list_length(answers) == 0);
    verin_value_free(answers);
    verin_value_free(domains);
    verin_value_free(binding);
    verin_value_free(positive);
    verin_value_free(unknowns);
    verin_value_free(unknown);

    /* Ring membership and evaluation are native, not Python wrapper state. */
    verin_value *pair = NULL;
    verin_expression field, ring, variable, owner, polynomial, evaluated;
    CHECK(verin_finite_field(ctx, 3, NULL, &field) == VERIN_OK);
    verin_value* x_name = NULL;
    CHECK(verin_value_new_text("x", 1, &x_name) == VERIN_OK);
    CHECK(verin_polynomial_ring(ctx, x_name, field, NULL, &pair) == VERIN_OK);
    CHECK(verin_value_list_length(pair) == 2);
    CHECK(verin_value_expression(verin_value_list_item(pair, 0), &ring) == VERIN_OK);
    CHECK(verin_value_expression(verin_value_list_item(pair, 1), &variable) == VERIN_OK);
    verin_value_free(pair);
    CHECK(verin_ring(ctx, variable, NULL, &owner) == VERIN_OK && owner == ring);
    CHECK(verin_polynomial_ring_apply(ctx, ring, sum, NULL, &polynomial) == VERIN_OK);
    verin_value* point = verin_value_new_expression(two);
    CHECK(verin_polynomial_ring_evaluate(ctx, polynomial, point, NULL, &evaluated) == VERIN_OK);
    check_text(ctx, evaluated, "1");

    verin_value *y_name = NULL, *names = NULL, *points = NULL, *binding_x = NULL, *binding_y = NULL;
    CHECK(verin_value_new_text("y", 1, &y_name) == VERIN_OK);
    const verin_value* name_items[] = {x_name, y_name};
    CHECK(verin_value_new_list(name_items, 2, &names) == VERIN_OK);
    CHECK(verin_polynomial_ring(ctx, names, field, NULL, &pair) == VERIN_OK);
    verin_expression y_variable;
    CHECK(verin_value_list_length(pair) == 3);
    CHECK(verin_value_expression(verin_value_list_item(pair, 1), &variable) == VERIN_OK);
    CHECK(verin_value_expression(verin_value_list_item(pair, 2), &y_variable) == VERIN_OK);
    CHECK(verin_multiply(ctx, variable, y_variable, &polynomial) == VERIN_OK);
    const verin_value* x_binding[] = {verin_value_list_item(pair, 1), point};
    const verin_value* y_binding[] = {verin_value_list_item(pair, 2), point};
    CHECK(verin_value_new_list(x_binding, 2, &binding_x) == VERIN_OK);
    CHECK(verin_value_new_list(y_binding, 2, &binding_y) == VERIN_OK);
    const verin_value* binding_items[] = {binding_x, binding_y};
    CHECK(verin_value_new_list(binding_items, 2, &points) == VERIN_OK);
    CHECK(verin_polynomial_ring_evaluate(ctx, polynomial, points, NULL, &evaluated) == VERIN_OK);
    check_text(ctx, evaluated, "1");
    verin_value_free(binding_y);
    verin_value_free(binding_x);
    verin_value_free(points);
    verin_value_free(pair);
    verin_value_free(names);
    verin_value_free(y_name);
    verin_value_free(x_name);

    verin_value *row = NULL, *rows = NULL;
    const verin_value* row_items[] = {point};
    CHECK(verin_value_new_list(row_items, 1, &row) == VERIN_OK);
    const verin_value* row_list[] = {row};
    CHECK(verin_value_new_list(row_list, 1, &rows) == VERIN_OK);
    verin_matrix_options matrix_options;
    verin_matrix_options_init(&matrix_options);
    matrix_options.entry_domain = field;
    verin_expression strict_matrix, squared_matrix;
    CHECK(verin_matrix(ctx, rows, &matrix_options, &strict_matrix) == VERIN_OK);
    verin_truth invertible;
    CHECK(verin_is_invertible(ctx, strict_matrix, NULL, &invertible) == VERIN_OK);
    CHECK(invertible == VERIN_TRUE);
    CHECK(verin_construct(ctx, "Integers", 8, NULL, 0, &matrix_options.entry_domain) == VERIN_OK);
    verin_expression integer_matrix;
    CHECK(verin_matrix(ctx, rows, &matrix_options, &integer_matrix) == VERIN_OK);
    CHECK(verin_is_invertible(ctx, integer_matrix, NULL, &invertible) == VERIN_OK);
    CHECK(invertible == VERIN_FALSE);
    CHECK(verin_matrix_multiply(ctx, strict_matrix, strict_matrix, NULL, &squared_matrix) == VERIN_OK);
    CHECK(verin_entry(ctx, squared_matrix, 0, 0, NULL, &evaluated) == VERIN_OK);
    check_text(ctx, evaluated, "1");
    CHECK(verin_minimal_polynomial(ctx, strict_matrix, x, NULL, &polynomial) == VERIN_OK);
    verin_value* at_one = verin_value_new_expression(parse(ctx, "1"));
    CHECK(verin_polynomial_ring_evaluate(ctx, polynomial, at_one, NULL, &evaluated) == VERIN_OK);
    check_text(ctx, evaluated, "2"); /* 1 - 2 in characteristic three. */
    verin_value_free(at_one);
    verin_value_free(rows);
    verin_value_free(row);
    verin_value_free(point);

    /* Shape facts survive deferral, including a symbolic product. */
    verin_expression real_set, dims, matrix_set, left_matrix, right_matrix, product, inverse;
    CHECK(verin_construct(ctx, "Reals", 5, NULL, 0, &real_set) == VERIN_OK);
    verin_expression dimensions[] = {two, two};
    CHECK(verin_construct(ctx, "tuple", 5, dimensions, 2, &dims) == VERIN_OK);
    CHECK(verin_power(ctx, real_set, dims, &matrix_set) == VERIN_OK);
    verin_symbol_options matrix_symbol;
    verin_symbol_options_init(&matrix_symbol);
    matrix_symbol.domain = matrix_set;
    CHECK(verin_symbol(ctx, "A", 1, &matrix_symbol, &left_matrix) == VERIN_OK);
    CHECK(verin_symbol(ctx, "B", 1, &matrix_symbol, &right_matrix) == VERIN_OK);
    CHECK(verin_multiply(ctx, left_matrix, right_matrix, &product) == VERIN_OK);
    CHECK(verin_inverse(ctx, product, NULL, &inverse) == VERIN_OK);
    verin_value *shape = NULL;
    CHECK(verin_shape(ctx, inverse, NULL, &shape) == VERIN_OK);
    CHECK(verin_value_list_length(shape) == 2);
    CHECK(verin_value_expression(verin_value_list_item(shape, 0), &evaluated) == VERIN_OK && evaluated == two);
    verin_value_free(shape);

    /* Rectangular echelon forms expose shape before evaluation. */
    verin_expression three, rectangular, echelon;
    CHECK(verin_integer(ctx, 3, &three) == VERIN_OK);
    CHECK(verin_zero_matrix(ctx, 2, 3, NULL, &rectangular) == VERIN_OK);
    CHECK(verin_echelon_form_lazy(ctx, rectangular, NULL, &echelon) == VERIN_OK);
    CHECK(verin_shape(ctx, echelon, NULL, &shape) == VERIN_OK);
    CHECK(verin_value_list_length(shape) == 2);
    CHECK(verin_value_expression(verin_value_list_item(shape, 0), &evaluated) == VERIN_OK && evaluated == two);
    CHECK(verin_value_expression(verin_value_list_item(shape, 1), &evaluated) == VERIN_OK && evaluated == three);
    verin_value_free(shape);
    CHECK(verin_evaluate(ctx, echelon, &evaluated) == VERIN_OK && evaluated == rectangular);

    /* Decimal text is not first converted to a C double. */
    verin_expression tenth = VERIN_NO_EXPRESSION;
    CHECK(verin_exact(ctx, "1e-1", VERIN_NUL_TERMINATED, NULL, &tenth) == VERIN_OK);
    CHECK(tenth == parse(ctx, "1/10"));

    /* Both layers use the shared numeric operations, but only Float rounds. */
    verin_expression third = parse(ctx, "1/3"), rounded, approximation, enclosure;
    verin_value* input = verin_value_new_expression(third);
    CHECK(input != NULL);
    CHECK(verin_context_set_bits(ctx, 3) == VERIN_OK);
    CHECK(verin_context_set_rounding(ctx, VERIN_ROUNDING_TOWARD_POSITIVE_INFINITY) == VERIN_OK);
    CHECK(verin_float(ctx, input, NULL, &rounded) == VERIN_OK);
    CHECK(rounded == parse(ctx, "Float(3/8, bits=3)"));
    CHECK(verin_numeric(ctx, third, NULL, &approximation) == VERIN_OK);
    CHECK(verin_context_set_rounding(ctx, VERIN_ROUNDING_TOWARD_NEGATIVE_INFINITY) == VERIN_OK);
    CHECK(verin_enclosure(ctx, approximation, NULL, &enclosure) == VERIN_OK);
    CHECK(enclosure == parse(ctx, "Interval(1/3, 1/3, false, false)"));
    char *digits = NULL, *end = NULL;
    size_t digit_length = 0;
    CHECK(verin_to_text(ctx, approximation, NULL, &digits, &digit_length) == VERIN_OK);
    if (digits != NULL) {
        CHECK(strtod(digits, &end) == 1.0 / 3.0);
        CHECK(strcmp(end, "\xe2\x80\xa6") == 0);
    }
    verin_text_free(digits);
    CHECK(verin_float(ctx, input, NULL, &rounded) == VERIN_OK);
    CHECK(rounded == parse(ctx, "Float(5/16, bits=3)"));
    verin_value_free(input);

    /* Text needs an explicit reading, and the C surface returns rectangles. */
    verin_value* decimal = NULL;
    CHECK(verin_value_new_text("0.1", VERIN_NUL_TERMINATED, &decimal) == VERIN_OK);
    CHECK(verin_float(ctx, decimal, NULL, &rounded) == VERIN_USAGE_ERROR);
    const char* message = verin_error_message(verin_context_error(ctx), NULL);
    CHECK(message != NULL && strstr(message, "printed") && strstr(message, "stored"));
    verin_float_options float_options;
    verin_float_options_init(&float_options);
    float_options.read_as = VERIN_FLOAT_READ_AS_PRINTED;
    CHECK(verin_float(ctx, decimal, &float_options, &rounded) == VERIN_OK);
    CHECK(rounded == parse(ctx, "Float(3/32, bits=3)"));
    CHECK(verin_context_set_rounding(ctx, VERIN_ROUNDING_NEAREST) == VERIN_OK);
    CHECK(verin_context_set_bits(ctx, 53) == VERIN_OK);
    CHECK(verin_float(ctx, decimal, &float_options, &rounded) == VERIN_OK);
    digits = NULL;
    CHECK(verin_to_text(ctx, rounded, NULL, &digits, &digit_length) == VERIN_OK);
    CHECK(digits != NULL && strcmp(digits, "0.1") == 0);
    verin_text_free(digits);
    verin_value_free(decimal);

    verin_expression real_interval, imaginary_interval, rectangle;
    CHECK(verin_numeric(ctx, parse(ctx, "2 - 3*I"), NULL, &approximation) == VERIN_OK);
    CHECK(verin_enclosure(ctx, approximation, NULL, &enclosure) == VERIN_OK);
    CHECK(verin_complex_interval_real(ctx, enclosure, NULL, &real_interval) == VERIN_OK);
    CHECK(verin_complex_interval_imaginary(ctx, enclosure, NULL, &imaginary_interval) == VERIN_OK);
    CHECK(real_interval == parse(ctx, "Interval(2, 2, false, false)"));
    CHECK(imaginary_interval == parse(ctx, "Interval(-3, -3, false, false)"));
    CHECK(verin_complex_interval(ctx, real_interval, imaginary_interval, NULL, &rectangle) == VERIN_OK);
    CHECK(enclosure == rectangle);

    /* Exact evaluation expands a power that ordinary construction keeps compact. */
    char power_digits[3102];
    power_digits[0] = '1';
    memset(power_digits + 1, '0', 3100);
    power_digits[3101] = '\0';
    verin_expression huge = parse(ctx, "10^3100"), huge_full = VERIN_NO_EXPRESSION;
    CHECK(huge != parse(ctx, power_digits));
    CHECK(verin_evaluate(ctx, huge, &huge_full) == VERIN_OK);
    CHECK(huge_full == parse(ctx, power_digits));
    CHECK(parse(ctx, "factorial(1000001)/factorial(1000000)") == parse(ctx, "1000001"));

    /* Calling a printed lexical function must not capture its arguments. */
    CHECK(parse(ctx, "(a ↦ (b ↦ a-b))(7)(2)") == parse(ctx, "5"));

    /* A held summand prints transparently but is not collected with x. */
    verin_expression held = VERIN_NO_EXPRESSION, held_sum = VERIN_NO_EXPRESSION;
    CHECK(verin_hold(ctx, x, NULL, &held) == VERIN_OK);
    CHECK(verin_add(ctx, held, x, &held_sum) == VERIN_OK);
    check_text(ctx, held_sum, "x + x");
    CHECK(held_sum == parse(ctx, "hold(x) + x"));

    /* Proved nonexistence is a successful limit call with inspectable evidence. */
    verin_symbol_options real;
    verin_symbol_options_init(&real);
    real.domain = parse(ctx, "ℝ");
    verin_expression t, no_limit, left, right;
    CHECK(verin_symbol(ctx, "t", 1, &real, &t) == VERIN_OK);
    verin_limit_options approach;
    verin_limit_options_init(&approach);
    approach.to = parse(ctx, "0");
    CHECK(verin_limit(ctx, parse(ctx, "1/t"), t, &approach, &no_limit) == VERIN_OK);
    CHECK(verin_no_limit_left(ctx, no_limit, NULL, &left) == VERIN_OK);
    CHECK(verin_no_limit_right(ctx, no_limit, NULL, &right) == VERIN_OK);
    CHECK(left == parse(ctx, "-∞"));
    CHECK(right == parse(ctx, "∞"));

    /* A real exponent gives distinct positive, zero and negative cases. */
    verin_expression exponent, limit_cases;
    CHECK(verin_symbol(ctx, "b", 1, &real, &exponent) == VERIN_OK);
    approach.side = VERIN_LIMIT_SIDE_RIGHT;
    CHECK(verin_limit(ctx, parse(ctx, "t^b"), t, &approach, &limit_cases) == VERIN_OK);
    CHECK(limit_cases == parse(ctx, "Piecewise((0, b > 0), (1, b = 0), otherwise=∞)"));
    approach.side = VERIN_LIMIT_SIDE_BOTH;

    /* Undecided limit results have inspectable parts and a next step. */
    approach.to = parse(ctx, "∞");
    verin_expression undecided, part;
    CHECK(verin_limit(ctx, parse(ctx, "exp(q*t)"), t, &approach, &undecided) == VERIN_OK);
    verin_value* incomplete = NULL;
    CHECK(verin_incomplete_parts(ctx, undecided, NULL, &incomplete) == VERIN_OK);
    CHECK(verin_value_list_length(incomplete) == 1);
    const verin_value* first_part = verin_value_list_item(incomplete, 0);
    CHECK(verin_value_expression(verin_value_list_item(first_part, 0), &part) == VERIN_OK);
    CHECK(part == undecided);
    char* description = NULL;
    size_t description_length = 0;
    CHECK(verin_describe(ctx, undecided, NULL, &description, &description_length) == VERIN_OK);
    CHECK(strstr(description, "no_method") != NULL);
    verin_text_free(description);
    verin_value_free(incomplete);

    /* Query the parser's own character catalogue. */
    verin_characters_options catalogue;
    verin_characters_options_init(&catalogue);
    catalogue.group = "relations";
    catalogue.group_length = VERIN_NUL_TERMINATED;
    catalogue.search = "NEQ";
    catalogue.search_length = VERIN_NUL_TERMINATED;
    verin_value* characters = NULL;
    CHECK(verin_characters(ctx, &catalogue, &characters) == VERIN_OK);
    CHECK(verin_value_list_length(characters) == 1);
    verin_value_free(characters);

    /* A typed rule uses `where` in C and requests a rewrite only if true. */
    verin_rule_options rule_options;
    verin_rule_options_init(&rule_options);
    rule_options.where = parse(ctx, "false");
    verin_expression rule, rewritten;
    CHECK(verin_rule(ctx, x, two, &rule_options, &rule) == VERIN_OK);
    verin_value* rules = NULL;
    verin_value* item = verin_value_new_expression(rule);
    const verin_value* entries[] = {item};
    CHECK(verin_value_new_list(entries, 1, &rules) == VERIN_OK);
    CHECK(verin_replace_matching(ctx, x, rules, NULL, &rewritten) == VERIN_OK);
    CHECK(rewritten == x);
    verin_value_free(rules);
    verin_value_free(item);

    /* Finite-set membership is decided through the generated conditions API. */
    verin_expression finite_set = parse(ctx, "FiniteSet(1, 3)"), membership;
    verin_truth member = VERIN_UNKNOWN;
    CHECK(verin_element_of(ctx, parse(ctx, "1"), finite_set, NULL, &membership) == VERIN_OK);
    CHECK(verin_always(ctx, membership, NULL, &member) == VERIN_OK);
    CHECK(member == VERIN_TRUE);
    CHECK(verin_element_of(ctx, parse(ctx, "2"), finite_set, NULL, &membership) == VERIN_OK);
    CHECK(verin_always(ctx, membership, NULL, &member) == VERIN_OK);
    CHECK(member == VERIN_FALSE);

    /* A typed operation with options. */
    verin_expression cube = parse(ctx, "(x + 1)^3"), expanded, derivative;
    CHECK(verin_expand(ctx, cube, NULL, &expanded) == VERIN_OK);
    check_text(ctx, expanded, "x³ + 3·x² + 3·x + 1");
    verin_derivative_options order;
    verin_derivative_options_init(&order);
    order.order = 2;
    CHECK(verin_derivative(ctx, expanded, x, &order, &derivative) == VERIN_OK);
    check_text(ctx, derivative, "6·x + 6");

    /* The generated Rubi choice reaches certified rules, and the result
       can be differentiated again without converting it to text. */
    verin_integrate_options integration;
    verin_integrate_options_init(&integration);
    integration.method = VERIN_INTEGRATE_METHOD_RUBI;
    verin_expression monomial = parse(ctx, "x^3");
    verin_expression primitive = VERIN_NO_EXPRESSION, back = VERIN_NO_EXPRESSION;
    CHECK(verin_integrate(ctx, monomial, x, &integration, &primitive) == VERIN_OK);
    CHECK(primitive == parse(ctx, "x^4/4"));
    CHECK(verin_derivative(ctx, primitive, x, NULL, &back) == VERIN_OK);
    CHECK(back == monomial);

    /* A proof of non-elementarity is a search record on the held part. */
    verin_integrate_options_init(&integration);
    integration.method = VERIN_INTEGRATE_METHOD_RISCH;
    const char* obstructions[] = {"x*exp(exp(x))", "1/(1+log(x)^13)", "2^(x^2)"};
    for (size_t i = 0; i < sizeof(obstructions) / sizeof(obstructions[0]); ++i) {
        CHECK(verin_integrate(ctx, parse(ctx, obstructions[i]), x, &integration, &primitive) == VERIN_OK);
        verin_value* diagnostics = NULL;
        CHECK(verin_incomplete_parts(ctx, primitive, NULL, &diagnostics) == VERIN_OK);
        const verin_value* attempts = verin_value_list_item(verin_value_list_item(diagnostics, 0), 3);
        CHECK(verin_value_list_length(attempts) == 1);
        const verin_attempt* attempt = verin_value_list_item(attempts, 0);
        char* outcome = NULL;
        size_t outcome_length = 0;
        CHECK(verin_value_text(verin_value_list_item(attempt, 1), &outcome, &outcome_length) == VERIN_OK);
        CHECK(strcmp(outcome, "not elementary") == 0);
        verin_text_free(outcome);
        verin_value_free(diagnostics);
    }

    /* A constant-base variable power can supply an exponential differential. */
    CHECK(verin_integrate(ctx, parse(ctx, "x*2^(x^2)"), x, &integration, &primitive) == VERIN_OK);
    CHECK(verin_derivative(ctx, primitive, x, NULL, &back) == VERIN_OK);
    CHECK(back == parse(ctx, "x*exp(log(2)*x^2)"));

    /* Repeated normal poles are reduced before the residue search. */
    CHECK(verin_integrate(ctx, parse(ctx, "((2+exp(x^2))-28*x*(x+1)*exp(x^2))/(2+exp(x^2))^15"), x,
                          &integration, &primitive) == VERIN_OK);
    bool complete = false;
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(x)/((2+exp(x))*(1+exp(x))^13)-13*exp(x)*log(2+exp(x))/(1+exp(x))^14"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    /* The rational-exponent Risch equation needs only its degree pivots. */
    CHECK(verin_integrate(ctx, parse(ctx, "x^128*(129*(1+x^2)^2-2*x^2)*exp(1/(1+x^2))/(1+x^2)^2"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(x^2+1/(1+exp(x)))*((exp(x)^129+1)*(2*x-exp(x)/(1+exp(x))^2)+129*exp(x)^129)"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log(x)))*(exp(x)*log(x)^2+(exp(x)+2)*log(x)*(2-log(x)/(1+log(x))^2)/x)"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log(x)))*(((1+2*x)*exp(x)*exp(x^2)+exp(x))*log(x)^2+(exp(x)*exp(x^2)+exp(x)+2)*log(x)*(2-log(x)/(1+log(x))^2)/x)"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log(x*exp(exp(x)))))*(((1+exp(x))*exp(exp(x))*exp(x)+exp(x))*log(x*exp(exp(x)))^2+(exp(exp(x))*exp(x)+exp(x)+2)*log(x*exp(exp(x)))*(2-log(x*exp(exp(x)))/(1+log(x*exp(exp(x))))^2)*(1/x+exp(x)))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log(x*exp(1/(1+exp(x))))))*(((1-exp(x)/(1+exp(x))^2)*exp(1/(1+exp(x)))*exp(x)+exp(x))*log(x*exp(1/(1+exp(x))))^2+(exp(1/(1+exp(x)))*exp(x)+exp(x)+2)*log(x*exp(1/(1+exp(x))))*(2-log(x*exp(1/(1+exp(x))))/(1+log(x*exp(1/(1+exp(x)))))^2)*(1/x-exp(x)/(1+exp(x))^2))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log((x+2)*exp(1/(1+log(x+1))))))*(((exp(1/(1+log(x+1)))*(1-1/(1+log(x+1)))+1)/(x+1))*log((x+2)*exp(1/(1+log(x+1))))^2+(exp(1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2)*log((x+2)*exp(1/(1+log(x+1))))*(2-log((x+2)*exp(1/(1+log(x+1))))/(1+log((x+2)*exp(1/(1+log(x+1)))))^2)*(1/(x+2)-1/((x+1)*(1+log(x+1))^2)))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log((x+2)*exp(x^2+1/(1+log(x+1))))))*((exp(x^2+1/(1+log(x+1)))*(2*x*(1+log(x+1))+(1-1/(1+log(x+1)))/(x+1))+1/(x+1))*log((x+2)*exp(x^2+1/(1+log(x+1))))^2+(exp(x^2+1/(1+log(x+1)))*(1+log(x+1))+log(x+1)+2)*log((x+2)*exp(x^2+1/(1+log(x+1))))*(2-log((x+2)*exp(x^2+1/(1+log(x+1))))/(1+log((x+2)*exp(x^2+1/(1+log(x+1)))))^2)*(1/(x+2)+2*x-1/((x+1)*(1+log(x+1))^2)))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/(1+log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))))*((exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))*((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))+(exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))+1)*(exp(x)/(1+exp(x))))*log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))^2+(exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))*(1+log(1+exp(x)))+log(1+exp(x))+2)*log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))*(2-log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x)))))/(1+log((x+2)*exp(log(1+exp(x))/2+1/(1+log(1+exp(x))))))^2)*(1/(x+2)+((1/2-1/(1+log(1+exp(x)))^2)*(exp(x)/(1+exp(x))))))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "-exp(-129*x+1/(1+exp(x)))*exp(x)^130/(1+exp(x))^2"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    /* A descended rate with an exact part is not an obstruction. */
    CHECK(verin_integrate(ctx, parse(ctx, "(1+1/x)*log(x*exp(x))"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp((log(1+t^2)*log(2+log(1+t^2))+1)/log(2+log(1+t^2)))*2*t/(1+t^2)*(1+log(1+t^2)*(1-1/((2+log(1+t^2))*log(2+log(1+t^2))^2)))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp((log(1+t^2)*log(2+t^2)+1)/log(2+t^2))*2*t*(log(1+t^2)*(1/(1+t^2)-1/((2+t^2)*log(2+t^2)^2))+1/(1+t^2))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "exp((log(1+t^2)*log((1+t^2)*(2+t^2)^2)+log((1+t^2)*(2+t^2)^2)^2+2)/(2*log((1+t^2)*(2+t^2)^2)))*2*t*(1/(1+t^2)+log(1+t^2)*(1/(1+t^2)+1/(2+t^2)-(1/(1+t^2)+2/(2+t^2))/log((1+t^2)*(2+t^2)^2)^2))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "1/(1+exp(t+exp(t^2))+exp(t)*exp(exp(t^2)))-t*(1+2*t*exp(t^2))*(exp(t+exp(t^2))+exp(t)*exp(exp(t^2)))/(1+exp(t+exp(t^2))+exp(t)*exp(exp(t^2)))^2"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "1/(1+exp(2*exp(x)))-2*x*exp(x)*exp(exp(x))^2/(1+exp(2*exp(x)))^2"), x,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "log(1+2*exp(t)+exp(t)^2)*log(1+exp(t))*exp(t)/(1+exp(t))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "(exp(t)+1)/(exp(t)^3+3*t*exp(t)^2+(3*t^2+1)*exp(t)+t^3+t+1)"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "(log((1+t^2)*(1+exp(t)))-log(1+t^2)+log(1+exp(t)))*exp(t)/(1+exp(t))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "(1+t*(1+(1/2-1/(1+log(1+exp(exp(t))))^2)*exp(t)*exp(exp(t))/(1+exp(exp(t)))))*exp(t+log(1+exp(exp(t)))/2+1/(1+log(1+exp(exp(t)))))"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    CHECK(verin_integrate(ctx, parse(ctx, "1/(1+exp(exp(t))+exp(exp(t)+log(1+exp(t))))-t*exp(t)*(exp(exp(t))+(1+1/(1+exp(t)))*exp(exp(t)+log(1+exp(t))))/(1+exp(exp(t))+exp(exp(t)+log(1+exp(t))))^2"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    verin_symbol_options positive_coordinate;
    verin_symbol_options_init(&positive_coordinate);
    positive_coordinate.domain = parse(ctx, "PositiveReals");
    verin_expression p;
    CHECK(verin_symbol(ctx, "p", 1, &positive_coordinate, &p) == VERIN_OK);
    CHECK(verin_integrate(ctx, parse(ctx, "exp(1/log((p+2)*(1+log(p+1)^2))-log((p+2)*(1+log(p+1)^2))/2)*(1/((p+1)*(1+log(p+1)^2))-log(p+1)/(2*(p+2))-log(p+1)*(1/(p+2)+2*log(p+1)/((p+1)*(1+log(p+1)^2)))/log((p+2)*(1+log(p+1)^2))^2)"), p,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "log(p^2+2*p+1)*log(p+1)/(p+1)"), p,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);

    /* The same generated entry point finds a complete real radical primitive. */
    verin_expression coordinate = VERIN_NO_EXPRESSION;
    CHECK(verin_symbol(ctx, "radical_x", 9, &real, &coordinate) == VERIN_OK);
    verin_integrate_options_init(&integration);
    CHECK(verin_integrate(ctx, parse(ctx, "sqrt(radical_x + sqrt(radical_x))"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);
    CHECK(verin_integrate(ctx, parse(ctx, "(2*radical_x^2 + 3)^(-5/2)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "arctan(3*radical_x)^(5/2)/(1+9*radical_x^2)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    verin_expression radical_a;
    CHECK(verin_symbol(ctx, "radical_a", 9, &real, &radical_a) == VERIN_OK);
    CHECK(verin_integrate(ctx,
                          parse(ctx, "sqrt((radical_a-radical_x)/(radical_a+radical_x))/radical_x"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "(2+radical_x)^2*exp(radical_a*radical_x)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    verin_expression radical_b;
    CHECK(verin_symbol(ctx, "radical_b", 9, &real, &radical_b) == VERIN_OK);
    CHECK(verin_integrate(ctx,
                          parse(ctx, "1/(radical_a*radical_x^2+radical_b*radical_x+1)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "radical_x^2*(2+3*radical_x^4)^(1/4)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "sqrt(radical_x^2+20)/(radical_x+2)^2"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "1/(cos(radical_x)+sin(radical_x)-1)"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    CHECK(verin_integrate(ctx,
                          parse(ctx, "1/(exp(radical_x/2)+exp(radical_x/3))"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);

    integration.method = VERIN_INTEGRATE_METHOD_RUBI;
    CHECK(verin_integrate(ctx,
                          parse(ctx, "artanh(tanh(2+radical_x))^4"),
                          coordinate, &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK);
    CHECK(complete);
    verin_integrate_options_init(&integration);

    /* A definite integral uses the same shared options, and can be
       enclosed before its symbolic result is forced. */
    verin_value* over = verin_value_new_expression(parse(ctx, "(0, 2)"));
    verin_integrate_options_init(&integration);
    integration.over = over;
    verin_expression definite = VERIN_NO_EXPRESSION, integral_ball = VERIN_NO_EXPRESSION;
    CHECK(verin_integrate(ctx, monomial, x, &integration, &definite) == VERIN_OK);
    CHECK(verin_numeric(ctx, definite, NULL, &integral_ball) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(definite == parse(ctx, "4"));
    verin_value_free(over);

    /* Certified quadrature encloses the original rational ray, not a primitive. */
    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "1/(1+t)^2"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_numeric(ctx, definite, NULL, &integral_ball) == VERIN_OK);
    verin_expression ray_enclosure;
    CHECK(verin_enclosure(ctx, integral_ball, NULL, &ray_enclosure) == VERIN_OK);
    CHECK(ray_enclosure == parse(ctx, "Interval(1, 1, false, false)"));
    verin_numeric_options low_precision;
    verin_numeric_options_init(&low_precision);
    verin_value* ray_bits = verin_value_new_expression(parse(ctx, "8"));
    low_precision.bits = ray_bits;
    CHECK(verin_integrate(ctx, parse(ctx, "exp(-t)/(1+t)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_numeric(ctx, definite, &low_precision, &integral_ball) == VERIN_OK);
    CHECK(verin_enclosure(ctx, integral_ball, NULL, &ray_enclosure) == VERIN_OK);
    CHECK(verin_element_of(ctx, parse(ctx, "596347/1000000"), ray_enclosure, NULL, &membership) == VERIN_OK);
    CHECK(verin_always(ctx, membership, NULL, &member) == VERIN_OK && member == VERIN_TRUE);
    verin_value_free(ray_bits);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "exp(2*t-3)*t/(1+t^4)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    /* A half-line contour may indent a removable sine pole. */
    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "sin(t)/t"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(definite == parse(ctx, "pi/2"));
    CHECK(verin_integrate(ctx, parse(ctx, "sin(t)*(1/t+(1-8*t^2-t^4)/(1+t^2)^3)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "cos(t-pi/2)/t"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(definite == parse(ctx, "pi/2"));
    CHECK(verin_integrate(ctx, parse(ctx, "log(t)/(t^2-1)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK);
    CHECK(complete);
    CHECK(verin_integrate(ctx, parse(ctx, "log(t^2)^2/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    /* A positive rational logarithm can have complex zeros and poles. */
    over = verin_value_new_expression(parse(ctx, "(-∞, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "log(1+t^2)/(1+t^2)^2"), t, &integration, &definite) == VERIN_OK);
    ray_bits = verin_value_new_expression(parse(ctx, "8"));
    low_precision.bits = ray_bits;
    CHECK(verin_numeric(ctx, definite, &low_precision, &integral_ball) == VERIN_OK);
    CHECK(verin_enclosure(ctx, integral_ball, NULL, &ray_enclosure) == VERIN_OK);
    CHECK(verin_element_of(ctx, parse(ctx, "60678976/100000000"), ray_enclosure, NULL, &membership) == VERIN_OK);
    CHECK(verin_always(ctx, membership, NULL, &member) == VERIN_OK && member == VERIN_TRUE);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(ray_bits);
    CHECK(verin_integrate(ctx, parse(ctx, "log((t^2-1)/(t^2+4))/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "cos(t+pi/3)/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(-∞, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "cos(pi*t)/(t^2-1/4)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(definite == parse(ctx, "-2*pi"));
    CHECK(verin_integrate(ctx, parse(ctx, "log(abs((t-1)/(t+1)))^2"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "log(abs((t-1)/(t+1)))^2/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "log((t^2+1)/2)/(t^2-1)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "log(2*t^2)/(2*t^2-1)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "log((t^2+4)/(1+4*t^2))*(t^2+t-1)/(1+t^2)^2"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    verin_expression fourier_rate;
    CHECK(verin_symbol(ctx, "fourier_rate", 12, &real, &fourier_rate) == VERIN_OK);
    over = verin_value_new_expression(parse(ctx, "(0, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "cos(t)*((1-t)/(1+t^2)-2*t*(t^2-3)/(1+t^2)^3)"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "t*log((t^2+t+1)/(t^2-t+1))/(1+t^2)"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "(1-2*t-t^2)*log((t+2)/(t+3))/(1+t^2)^2"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "(2*t^4+20*t^3+30*t^2-20*t-12)*log((t+2)/(t+3))^2/(1+t^2)^3"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "log(t/(t+1))^2/(t^2+(t+1)^2)"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "cos(fourier_rate*t)/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "t*sin(fourier_rate*t)/(1+t^2)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(-∞, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "(-t^6-4*t^4-11*t^2+4)*log((t^2+t+2)/(t^2-t+2))^2/(1+t^2)^4"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    CHECK(verin_integrate(ctx, parse(ctx, "(1+t)*exp(I*(fourier_rate*t+1))/(1+t^2)^2"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    verin_integrate_options_init(&integration);
    integration.method = VERIN_INTEGRATE_METHOD_RISCH;
    CHECK(verin_integrate(ctx, parse(ctx, "t*log(abs(t^2-1))^3"), t,
                          &integration, &primitive) == VERIN_OK);
    CHECK(verin_is_complete(ctx, primitive, NULL, &complete) == VERIN_OK && complete);
    verin_integrate_options_init(&integration);

    verin_expression ray_endpoint;
    CHECK(verin_symbol(ctx, "ray_endpoint", 12, &real, &ray_endpoint) == VERIN_OK);
    over = verin_value_new_expression(parse(ctx, "(ray_endpoint, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "1/(1+t^4)^2"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK && complete);
    verin_value_free(over);

    over = verin_value_new_expression(parse(ctx, "(ray_endpoint, ∞)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "cos(2*t-2*ray_endpoint)/(1+(2*t-2*ray_endpoint)^2)"), t,
                          &integration, &definite) == VERIN_OK);
    CHECK(verin_evaluate(ctx, definite, &definite) == VERIN_OK);
    CHECK(definite == parse(ctx, "exp(-1)*pi/4"));
    verin_value_free(over);

    /* The enclosure of ∫₀¹ sinh(t) dt contains cosh(1) − 1. */
    over = verin_value_new_expression(parse(ctx, "(0, 1)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "sinh(t)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_numeric(ctx, definite, NULL, &integral_ball) == VERIN_OK);
    CHECK(verin_enclosure(ctx, integral_ball, NULL, &enclosure) == VERIN_OK);
    CHECK(verin_element_of(ctx, parse(ctx, "54308063481524377847790562075706168260/10^38"),
                           enclosure, NULL, &membership) == VERIN_OK);
    CHECK(verin_always(ctx, membership, NULL, &member) == VERIN_OK);
    CHECK(member == VERIN_TRUE);
    verin_value_free(over);

    /* A parameter split can occur inside the antiderivative's product. */
    verin_expression rate;
    CHECK(verin_symbol(ctx, "rate", 4, &real, &rate) == VERIN_OK);
    over = verin_value_new_expression(parse(ctx, "(0, 1)"));
    integration.over = over;
    CHECK(verin_integrate(ctx, parse(ctx, "2*exp(rate*t)"), t, &integration, &definite) == VERIN_OK);
    CHECK(verin_is_complete(ctx, definite, NULL, &complete) == VERIN_OK);
    CHECK(complete);
    verin_value_free(over);

    verin_to_text_options latex;
    verin_to_text_options_init(&latex);
    latex.form = VERIN_TO_TEXT_FORM_LATEX;
    char* text = NULL;
    CHECK(verin_to_text(ctx, parse(ctx, "x^2"), &latex, &text, NULL) == VERIN_OK);
    CHECK(text != NULL && strcmp(text, "x^{2}") == 0);
    verin_text_free(text);

    /* Errors: a status, then the details from the context. */
    verin_expression quotient = 12345;
    verin_status status = verin_divide(ctx, x, parse(ctx, "0"), &quotient);
    CHECK(status == VERIN_MATHEMATICAL_ERROR);
    CHECK(quotient == VERIN_NO_EXPRESSION);
    const verin_error* error = verin_context_error(ctx);
    CHECK(verin_error_kind(error) == VERIN_ERROR_UNDEFINED);
    CHECK(strcmp(verin_error_kind_name(error), "Undefined") == 0);
    CHECK(strlen(verin_error_message(error, NULL)) > 0);
    CHECK(strcmp(verin_status_name(status), "MathematicalError") == 0);
    CHECK(verin_symbol(NULL, "y", 1, NULL, &x) == VERIN_USAGE_ERROR);

    /* The generic entry point, by name, with a misspelling first. */
    verin_value* argument = verin_value_new_expression(cube);
    const verin_value* arguments[] = {argument};
    verin_value* result = NULL;
    CHECK(verin_operation_call(ctx, "expnad", VERIN_NUL_TERMINATED, arguments, 1, &result) ==
          VERIN_USAGE_ERROR);
    error = verin_context_error(ctx);
    CHECK(verin_error_kind(error) == VERIN_ERROR_UNKNOWN_NAME);
    CHECK(verin_error_suggestion_count(error) >= 1 &&
          strcmp(verin_error_suggestion(error, 0, NULL), "expand") == 0);
    CHECK(verin_operation_call(ctx, "expand", 6, arguments, 1, &result) == VERIN_OK);
    verin_expression generic = VERIN_NO_EXPRESSION;
    CHECK(verin_value_expression(result, &generic) == VERIN_OK);
    CHECK(verin_evaluate(ctx, expanded, &expanded) == VERIN_OK);
    CHECK(generic == expanded);

    /* Serialized values move between workspaces. */
    uint8_t* bytes = NULL;
    size_t length = 0;
    CHECK(verin_value_serialize(ctx, result, &bytes, &length) == VERIN_OK);
    CHECK(length > 16 && memcmp(bytes + 8, "VALU", 4) == 0);
    verin_workspace* other = NULL;
    verin_context* other_ctx = NULL;
    CHECK(verin_workspace_new(&other) == VERIN_OK);
    CHECK(verin_context_new(other, &other_ctx) == VERIN_OK);
    verin_value* copy = NULL;
    CHECK(verin_value_deserialize(other_ctx, bytes, length, &copy) == VERIN_OK);
    verin_expression copied = VERIN_NO_EXPRESSION;
    CHECK(verin_value_expression(copy, &copied) == VERIN_OK);
    check_text(other_ctx, copied, "x³ + 3·x² + 3·x + 1");
    verin_expression mixed;
    CHECK(verin_add(other_ctx, copied, x, &mixed) == VERIN_USAGE_ERROR);
    CHECK(verin_error_kind(verin_context_error(other_ctx)) == VERIN_ERROR_WORKSPACE_MISMATCH);

    /* Free everything: nothing is left. */
    verin_bytes_free(bytes);
    verin_value_free(copy);
    verin_value_free(result);
    verin_value_free(argument);
    verin_context_free(other_ctx);
    verin_workspace_free(other);
    verin_context_free(ctx);
    verin_workspace_free(workspace);
    CHECK(verin_live_objects() == 0);

    if (failures > 0) {
        fprintf(stderr, "%d checks failed\n", failures);
        return 1;
    }
    printf("ok\n");
    return 0;
}
