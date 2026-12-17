/* A C program using the C API end to end: create, parse, operate, print,
 * errors, options, the generic entry point, serialized values, and freeing
 * everything. Compiled and run by program.rs; prints "ok" on success. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "cedar.h"

static int failures = 0;

#define CHECK(condition)                                                    \
    do {                                                                    \
        if (!(condition)) {                                                 \
            fprintf(stderr, "%s:%d: check failed: %s\n", __FILE__, __LINE__, \
                    #condition);                                            \
            failures++;                                                     \
        }                                                                   \
    } while (0)

/* Prints an expression and checks the text. */
static void check_text(cedar_context* ctx, cedar_expression e, const char* expected) {
    char* text = NULL;
    size_t length = 0;
    CHECK(cedar_to_text(ctx, e, NULL, &text, &length) == CEDAR_OK);
    if (text != NULL) {
        CHECK(strlen(text) == length);
        if (strcmp(text, expected) != 0) {
            fprintf(stderr, "printed '%s', expected '%s'\n", text, expected);
            failures++;
        }
    }
    cedar_text_free(text);
}

static cedar_expression parse(cedar_context* ctx, const char* text) {
    cedar_expression result = CEDAR_NO_EXPRESSION;
    CHECK(cedar_parse(ctx, text, CEDAR_NUL_TERMINATED, NULL, &result) == CEDAR_OK);
    return result;
}

int main(void) {
    CHECK(cedar_abi_version() == CEDAR_ABI_VERSION);
    CHECK(strlen(cedar_version()) > 0);
    cedar_use_cache(false);

    cedar_workspace* workspace = NULL;
    cedar_context* ctx = NULL;
    CHECK(cedar_workspace_new(&workspace) == CEDAR_OK);
    CHECK(cedar_context_new(workspace, &ctx) == CEDAR_OK);

    /* Build x + 2 and print it. */
    cedar_expression x, two, sum;
    CHECK(cedar_symbol(ctx, "x", 1, NULL, &x) == CEDAR_OK);
    CHECK(cedar_integer(ctx, 2, &two) == CEDAR_OK);
    CHECK(cedar_add(ctx, x, two, &sum) == CEDAR_OK);
    check_text(ctx, sum, "x + 2");
    CHECK(sum == parse(ctx, "2 + x")); /* equal expressions, equal handles */

    /* A typed operation with options. */
    cedar_expression cube = parse(ctx, "(x + 1)^3"), expanded, derivative;
    CHECK(cedar_expand(ctx, cube, NULL, &expanded) == CEDAR_OK);
    check_text(ctx, expanded, "x³ + 3·x² + 3·x + 1");
    cedar_derivative_options order;
    cedar_derivative_options_init(&order);
    order.order = 2;
    CHECK(cedar_derivative(ctx, expanded, x, &order, &derivative) == CEDAR_OK);
    check_text(ctx, derivative, "6·x + 6");

    cedar_to_text_options latex;
    cedar_to_text_options_init(&latex);
    latex.form = CEDAR_TO_TEXT_FORM_LATEX;
    char* text = NULL;
    CHECK(cedar_to_text(ctx, parse(ctx, "x^2"), &latex, &text, NULL) == CEDAR_OK);
    CHECK(text != NULL && strcmp(text, "x^{2}") == 0);
    cedar_text_free(text);

    /* Errors: a status, then the details from the context. */
    cedar_expression quotient = 12345;
    cedar_status status = cedar_divide(ctx, x, parse(ctx, "0"), &quotient);
    CHECK(status == CEDAR_MATHEMATICAL_ERROR);
    CHECK(quotient == CEDAR_NO_EXPRESSION);
    const cedar_error* error = cedar_context_error(ctx);
    CHECK(cedar_error_kind(error) == CEDAR_ERROR_UNDEFINED);
    CHECK(strcmp(cedar_error_kind_name(error), "Undefined") == 0);
    CHECK(strlen(cedar_error_message(error, NULL)) > 0);
    CHECK(strcmp(cedar_status_name(status), "MathematicalError") == 0);
    CHECK(cedar_symbol(NULL, "y", 1, NULL, &x) == CEDAR_USAGE_ERROR);

    /* The generic entry point, by name, with a misspelling first. */
    cedar_value* argument = cedar_value_new_expression(cube);
    const cedar_value* arguments[] = {argument};
    cedar_value* result = NULL;
    CHECK(cedar_operation_call(ctx, "expnad", CEDAR_NUL_TERMINATED, arguments, 1, &result) ==
          CEDAR_USAGE_ERROR);
    error = cedar_context_error(ctx);
    CHECK(cedar_error_kind(error) == CEDAR_ERROR_UNKNOWN_NAME);
    CHECK(cedar_error_suggestion_count(error) >= 1 &&
          strcmp(cedar_error_suggestion(error, 0, NULL), "expand") == 0);
    CHECK(cedar_operation_call(ctx, "expand", 6, arguments, 1, &result) == CEDAR_OK);
    cedar_expression generic = CEDAR_NO_EXPRESSION;
    CHECK(cedar_value_expression(result, &generic) == CEDAR_OK);
    CHECK(generic == expanded);

    /* Serialized values move between workspaces. */
    uint8_t* bytes = NULL;
    size_t length = 0;
    CHECK(cedar_value_serialize(ctx, result, &bytes, &length) == CEDAR_OK);
    CHECK(length > 16 && memcmp(bytes + 8, "VALU", 4) == 0);
    cedar_workspace* other = NULL;
    cedar_context* other_ctx = NULL;
    CHECK(cedar_workspace_new(&other) == CEDAR_OK);
    CHECK(cedar_context_new(other, &other_ctx) == CEDAR_OK);
    cedar_value* copy = NULL;
    CHECK(cedar_value_deserialize(other_ctx, bytes, length, &copy) == CEDAR_OK);
    cedar_expression copied = CEDAR_NO_EXPRESSION;
    CHECK(cedar_value_expression(copy, &copied) == CEDAR_OK);
    check_text(other_ctx, copied, "x³ + 3·x² + 3·x + 1");
    cedar_expression mixed;
    CHECK(cedar_add(other_ctx, copied, x, &mixed) == CEDAR_USAGE_ERROR);
    CHECK(cedar_error_kind(cedar_context_error(other_ctx)) == CEDAR_ERROR_WORKSPACE_MISMATCH);

    /* Free everything: nothing is left. */
    cedar_bytes_free(bytes);
    cedar_value_free(copy);
    cedar_value_free(result);
    cedar_value_free(argument);
    cedar_context_free(other_ctx);
    cedar_workspace_free(other);
    cedar_context_free(ctx);
    cedar_workspace_free(workspace);
    CHECK(cedar_live_objects() == 0);

    if (failures > 0) {
        fprintf(stderr, "%d checks failed\n", failures);
        return 1;
    }
    printf("ok\n");
    return 0;
}
