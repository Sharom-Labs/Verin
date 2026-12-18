/* Session services through the installed header and library. */
#include "verin.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

#define OK(call) assert((call) == VERIN_OK)
#define N VERIN_NUL_TERMINATED
#define item verin_value_list_item
#define length verin_value_list_length
typedef verin_expression Expr;
typedef verin_value Value;
typedef verin_context Context;

static Expr parse(Context *ctx, const char *text) {
    Expr e;
    OK(verin_parse(ctx, text, N, NULL, &e));
    return e;
}

static bool equal(const Value *v, const char *expected) {
    char *data;
    size_t n;
    OK(verin_value_text(v, &data, &n));
    bool same = n == strlen(expected) && !memcmp(data, expected, n);
    verin_text_free(data);
    return same;
}

static const Value *field(const Value *record, const char *name) {
    for (size_t i = 0; i < length(record); ++i) {
        const Value *pair = item(record, i);
        if (equal(item(pair, 0), name)) return item(pair, 1);
    }
    return NULL;
}

static int64_t integer(const Value *v) {
    int64_t n;
    OK(verin_value_integer(v, &n));
    return n;
}

static Expr expression(const Value *v) {
    Expr e;
    OK(verin_value_expression(v, &e));
    return e;
}

static void settings(Context *ctx, Context *other) {
    Value *v;
    OK(verin_context_set_digits(ctx, 50));
    OK(verin_context_settings(ctx, &v));
    assert(integer(field(v, "bits")) == 167);
    verin_value_free(v);
    OK(verin_context_set_bits(ctx, 80));
    OK(verin_context_set_threads(ctx, 1));
    OK(verin_context_set_rounding(ctx, VERIN_ROUNDING_TOWARD_ZERO));
    OK(verin_context_set_recording(ctx, true));
    OK(verin_context_set_minimum_evidence(ctx, VERIN_MINIMUM_EVIDENCE_LEAN_CERTIFIED));
    OK(verin_context_set_minimum_evidence(ctx, VERIN_MINIMUM_EVIDENCE_NUMERICALLY_CHECKED));
    OK(verin_context_set_minimum_evidence(ctx, VERIN_MINIMUM_EVIDENCE_VERIN_PROVED));
    const int32_t invalid[] = {INT32_MIN, -1, 4, 5, 6, INT32_MAX};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i) {
        assert(verin_context_set_minimum_evidence(ctx, invalid[i]) == VERIN_USAGE_ERROR);
        const verin_error *error = verin_context_error(ctx);
        assert(verin_error_kind(error) == VERIN_ERROR_INVALID_ARGUMENT);
        assert(!strcmp(verin_error_parameter(error, NULL), "minimum_evidence"));
    }
    OK(verin_context_set_time_limit(ctx, 2.5));
    OK(verin_context_set_memory_limit_engine(ctx, 50000000));
    OK(verin_context_set_memory_limit(ctx, 5000000000ULL));
    assert(verin_context_set_rounding(ctx, -1) == VERIN_USAGE_ERROR);
    assert(!strcmp(verin_error_parameter(verin_context_error(ctx), NULL), "rounding"));
    assert(verin_context_set_threads(ctx, 0) == VERIN_USAGE_ERROR);
    assert(verin_context_set_time_limit(ctx, -1) == VERIN_USAGE_ERROR);
    assert(!strcmp(verin_error_parameter(verin_context_error(ctx), NULL), "time_limit"));
    OK(verin_context_settings(ctx, &v));
    assert(!verin_context_error(ctx));
    assert(integer(field(v, "bits")) == 80 && integer(field(v, "threads")) == 1);
    assert(equal(field(v, "rounding"), "toward_zero"));
    assert(equal(field(v, "minimum_evidence"), "verin_proved"));
    bool flag;
    OK(verin_value_bool(field(v, "recording"), &flag));
    assert(flag && equal(field(v, "time_limit"), "2.5"));
    assert(integer(field(v, "memory_limit_engine")) == 50000000);
    assert(integer(field(v, "memory_limit")) == 5000000000LL);
    verin_value_free(v);
    OK(verin_context_settings(other, &v));
    assert(integer(field(v, "bits")) == 53);
    verin_value_free(v);
    OK(verin_context_set_time_limit(ctx, 0));
    OK(verin_context_set_memory_limit(ctx, 0));
    OK(verin_context_set_memory_limit_engine(ctx, 0));
}

static void structure_and_assume(Context *ctx) {
    Expr x = parse(ctx, "x"), root = parse(ctx, "sqrt(x^2)"), condition, guarded;
    Value *v, *head;
    OK(verin_structure(ctx, parse(ctx, "sin(x)"), &v));
    assert(equal(field(v, "kind"), "call"));
    assert(expression(item(field(v, "arguments"), 0)) == x);
    OK(verin_structure(ctx, expression(field(v, "head")), &head));
    assert(equal(field(field(head, "atom"), "name"), "sin"));
    verin_value_free(head);
    verin_value_free(v);
    OK(verin_structure(ctx, x, &v));
    assert(equal(field(field(v, "atom"), "name"), "x"));
    verin_value_free(v);
    OK(verin_structure(ctx, parse(ctx, "-6/14"), &v));
    assert(integer(field(field(v, "atom"), "numerator")) == -3);
    assert(integer(field(field(v, "atom"), "denominator")) == 7);
    verin_value_free(v);
    OK(verin_greater_than(ctx, x, parse(ctx, "0"), NULL, &condition));
    OK(verin_assume(ctx, root, condition, NULL, &guarded));
    OK(verin_structure(ctx, guarded, &v));
    assert(equal(field(v, "kind"), "guarded"));
    assert(expression(item(field(v, "arguments"), 0)) == x);
    assert(expression(item(field(v, "arguments"), 1)) == condition);
    verin_value_free(v);
    char *description;
    OK(verin_describe(ctx, guarded, NULL, &description, NULL));
    assert(strstr(description, "Guards:") && strstr(description, "no evidence attached"));
    verin_text_free(description);
    verin_truth answer;
    OK(verin_always(ctx, condition, NULL, &answer));
    assert(answer == VERIN_FALSE);
    OK(verin_sometimes(ctx, condition, NULL, &answer));
    assert(answer == VERIN_TRUE);
    Expr negative, lazy, result, expected;
    OK(verin_less_than(ctx, x, parse(ctx, "0"), NULL, &negative));
    OK(verin_allows(ctx, guarded, negative, NULL, &answer));
    assert(answer == VERIN_FALSE);
    verin_assume_options options;
    verin_assume_options_init(&options);
    options.refine = true;
    OK(verin_assume_lazy(ctx, root, negative, &options, &lazy));
    OK(verin_evaluate(ctx, lazy, &result));
    OK(verin_assume(ctx, parse(ctx, "-x"), negative, NULL, &expected));
    assert(result == expected);
    assert(parse(ctx, "sqrt(x^2)") == root && root != x);
}

static void release_holds(Context *ctx) {
    Expr value, ready;
    verin_parse_options options;
    verin_parse_options_init(&options);
    options.hold = true;
    OK(verin_parse(ctx, "(x+x)/x", N, &options, &value));
    assert(value != parse(ctx, "(x+x)/x"));
    OK(verin_evaluate(ctx, value, &ready));
    assert(ready == parse(ctx, "(x+x)/x"));
}

static void real_order(Context *ctx) {
    verin_symbol_options options;
    verin_symbol_options_init(&options);
    options.domain = parse(ctx, "Reals");
    Expr u, v;
    OK(verin_symbol(ctx, "order_u", N, &options, &u));
    OK(verin_symbol(ctx, "order_v", N, &options, &v));
    Expr impossible = parse(ctx, "(order_u > order_v) ∧ (order_v >= order_u)");
    verin_truth answer;
    OK(verin_sometimes(ctx, impossible, NULL, &answer));
    assert(answer == VERIN_FALSE);
}

static void recording(Context *ctx) {
    Expr input = parse(ctx, "(x+1)^3"), answer;
    OK(verin_expand(ctx, input, NULL, &answer));
    OK(verin_evaluate(ctx, answer, &answer));
    Value *steps, *cert, *data;
    OK(verin_recorded_steps(ctx, &steps));
    assert(length(steps) > 0);
    const Value *last = item(steps, length(steps)-1);
    assert(equal(field(last, "operation"), "expand"));
    assert(expression(item(field(last, "inputs"), 0)) == input);
    assert(expression(field(last, "output")) == answer);
    assert(verin_certificate_fields(ctx, steps, &data) == VERIN_USAGE_ERROR && !data);
    OK(verin_certificate(ctx, answer, &cert));
    assert(verin_value_kind(cert) == VERIN_VALUE_CERTIFICATE);
    OK(verin_certificate_fields(ctx, cert, &data));
    verin_value_free(cert);
    assert(expression(field(data, "claim")) != VERIN_NO_EXPRESSION);
    assert(integer(field(data, "version")) > 0);
    assert(field(data, "payload") && field(data, "cites") && field(data, "kind"));
    verin_value_free(data);
    verin_value_free(steps);
    OK(verin_context_set_recording(ctx, false));
    OK(verin_context_set_minimum_evidence(ctx, 0));
    OK(verin_context_settings(ctx, &data));
    assert(verin_value_kind(field(data, "minimum_evidence")) == VERIN_VALUE_NOTHING);
    verin_value_free(data);
}

static void lazy(verin_workspace *ws, Context *ctx) {
    Expr input = parse(ctx, "(x+2)^4"), pending, expected, forced;
    OK(verin_expand(ctx, input, NULL, &expected));
    OK(verin_expand_lazy(ctx, input, NULL, &pending));
    Value *v;
    OK(verin_structure(ctx, pending, &v));
    assert(equal(field(v, "kind"), "pending"));
    verin_value_free(v);
    size_t count = 0;
    for (;;) {
        OK(verin_step(ctx, pending, &v));
        if (field(v, "result")) break;
        assert(field(field(v, "step"), "kind"));
        assert(verin_workspace_restart(ws) == VERIN_USAGE_ERROR);
        verin_value_free(v);
        assert(++count < 1000);
    }
    OK(verin_evaluate(ctx, expected, &expected));
    assert(count > 0 && expression(field(v, "result")) == expected);
    verin_value_free(v);
    OK(verin_evaluate(ctx, pending, &forced));
    assert(forced == expected);
    /* A memoized result can still be observed as a computation. */
    OK(verin_step(ctx, pending, &v));
    assert(field(v, "step"));
    verin_value_free(v);
    OK(verin_step_close(ctx));
    OK(verin_expand_lazy(ctx, parse(ctx, "(x+3)^4"), NULL, &pending));
    OK(verin_step(ctx, pending, &v));
    assert(field(v, "step"));
    verin_value_free(v);
    OK(verin_step_close(ctx));
    OK(verin_expand_lazy(ctx, parse(ctx, "(x+4)^4"), NULL, &pending));
    OK(verin_context_set_memory_limit_engine(ctx, 1));
    assert(verin_step(ctx, pending, &v) == VERIN_INCOMPLETE && !v);
    assert(verin_error_resume(verin_context_error(ctx)));
    OK(verin_context_set_memory_limit_engine(ctx, 0));
    OK(verin_resume(ctx, &v));
    OK(verin_expand(ctx, parse(ctx, "(x+4)^4"), NULL, &expected));
    OK(verin_evaluate(ctx, expected, &expected));
    assert(expression(v) == expected);
    verin_value_free(v);
}

static void resume(Context *ctx) {
    Expr input = parse(ctx, "(x+5)^5"), pending, out = input;
    OK(verin_expand_lazy(ctx, input, NULL, &pending));
    /* A list result must stay a list, not an invalid pending expression. */
    Value *symbols;
    OK(verin_context_set_memory_limit_engine(ctx, 1));
    assert(verin_free_symbols(ctx, input, NULL, &symbols) == VERIN_INCOMPLETE && !symbols);
    assert(verin_error_resume(verin_context_error(ctx)));
    OK(verin_context_set_memory_limit_engine(ctx, 0));
    OK(verin_resume(ctx, &symbols));
    assert(length(symbols) == 1 && expression(item(symbols, 0)) == parse(ctx, "x"));
    verin_value_free(symbols);
    for (int lazy_call = 0; lazy_call < 2; ++lazy_call) {
        Value *v;
        /* The first evaluation memoizes its result. Interrupt a fresh call. */
        if (lazy_call) {
            input = parse(ctx, "(x+6)^5");
            OK(verin_expand_lazy(ctx, input, NULL, &pending));
        }
        OK(verin_context_set_memory_limit_engine(ctx, 1));
        verin_status status = lazy_call ? verin_evaluate(ctx, pending, &out)
                                       : verin_expand(ctx, input, NULL, &out);
        assert(status == VERIN_OK && out);
        Expr partial = out;
        assert(verin_resume(ctx, &v) == VERIN_INCOMPLETE && !v);
        assert(verin_error_kind(verin_context_error(ctx)) == VERIN_ERROR_INCOMPLETE);
        OK(verin_context_set_memory_limit_engine(ctx, 0));
        Value *parts;
        OK(verin_incomplete_parts(ctx, partial, NULL, &parts));
        assert(length(parts) == 1 && equal(item(item(parts, 0), 1), "memory_limit"));
        verin_value_free(parts);
        OK(verin_resume(ctx, &v));
        OK(verin_expand(ctx, input, NULL, &out));
        OK(verin_evaluate(ctx, out, &out));
        assert(expression(v) == out);
        verin_value_free(v);
        assert(verin_resume(ctx, &v) == VERIN_USAGE_ERROR && !v);
        if (lazy_call) {
            Expr saved;
            OK(verin_evaluate(ctx, pending, &saved));
            assert(saved == out);
        }
    }
}

static void resume_budgeted_lazy(Context *ctx) {
    Expr input = parse(ctx, "(x+7)^5"), pending, partial, expected;
    const verin_call_budget budget = {VERIN_BUDGET_TIME, 0, 0};
    verin_expand_options options;
    verin_expand_options_init(&options);
    options.budget = &budget;
    OK(verin_expand_lazy(ctx, input, &options, &pending));
    OK(verin_evaluate(ctx, pending, &partial));
    bool complete;
    OK(verin_is_complete(ctx, partial, NULL, &complete));
    assert(!complete);
    Value *value;
    /* Retry discards the old call cap but honors the new enclosing cap. */
    OK(verin_context_set_memory_limit_engine(ctx, 1));
    assert(verin_resume(ctx, &value) == VERIN_INCOMPLETE && !value);
    OK(verin_context_set_memory_limit_engine(ctx, 0));
    OK(verin_resume(ctx, &value));
    OK(verin_expand(ctx, input, NULL, &expected));
    OK(verin_evaluate(ctx, expected, &expected));
    assert(expression(value) == expected);
    verin_value_free(value);
}

static void persistence(Context *ctx) {
    const char *path = "session.work";
    Expr pending;
    (void)parse(ctx, "unlabelled_symbol");
    OK(verin_expand_lazy(ctx, parse(ctx, "(x+1)^2"), NULL, &pending));
    Value *name, *e = verin_value_new_expression(pending), *pair, *labels, *report;
    OK(verin_value_new_text("poly", N, &name));
    OK(verin_value_new_list((const Value*[]){name,e}, 2, &pair));
    OK(verin_value_new_list((const Value*[]){pair}, 1, &labels));
    OK(verin_context_set_memory_limit_engine(ctx, 1));
    assert(verin_save(ctx, path, N, labels, false, &report) == VERIN_INCOMPLETE && !report);
    verin_value_free(labels);
    OK(verin_context_set_memory_limit_engine(ctx, 0));
    OK(verin_resume(ctx, &report));
    assert(equal(item(field(report, "captured"), 0), "poly"));
    verin_value_free(report);
    verin_value_free(pair);
    verin_value_free(name);
    verin_value_free(e);
    verin_workspace *other;
    Context *fresh;
    OK(verin_workspace_new(&other));
    OK(verin_context_new(other, &fresh));
    Value *loaded;
    verin_symbol_options options;
    verin_symbol_options_init(&options);
    options.domain = parse(fresh, "Reals");
    Expr incompatible;
    OK(verin_symbol(fresh, "unlabelled_symbol", N, &options, &incompatible));
    assert(verin_load_into(fresh, path, N, &loaded) == VERIN_USAGE_ERROR && !loaded);
    assert(verin_error_kind(verin_context_error(fresh)) == VERIN_ERROR_NAME_CONFLICT);
    OK(verin_workspace_restart(other));
    verin_workspace_free(other);
    OK(verin_load_into(fresh, path, N, &loaded));
    assert(expression(field(field(loaded, "items"), "poly")) == parse(fresh, "x^2+2*x+1"));
    assert(field(loaded, "engine_version") && field(loaded, "saved_at"));
    verin_value_free(loaded);
    verin_context_free(fresh);
    assert(remove(path) == 0);
    assert(verin_load_into(ctx, path, N, &loaded) == VERIN_USAGE_ERROR && !loaded);
}

static void discrete_folds(Context *ctx) {
    Expr sum, product, approximation, enclosure;
    Value *k = verin_value_new_expression(parse(ctx, "fold_k"));
    Value *range = verin_value_new_expression(parse(ctx, "(2, 4)"));
    OK(verin_sum(ctx, parse(ctx, "fold_k^2"), k, range, NULL, &sum));
    OK(verin_product(ctx, parse(ctx, "fold_k"), k, range, NULL, &product));
    OK(verin_numeric(ctx, sum, NULL, &approximation));
    OK(verin_enclosure(ctx, approximation, NULL, &enclosure));
    assert(enclosure == parse(ctx, "Interval(29, 29, false, false)"));
    OK(verin_evaluate(ctx, sum, &sum));
    assert(sum == parse(ctx, "29") && product == parse(ctx, "24"));
    verin_value_free(range);
    verin_value_free(k);
}

int main(void) {
    verin_workspace *ws;
    Context *a, *b;
    OK(verin_workspace_new(&ws));
    OK(verin_context_new(ws, &a));
    OK(verin_context_new(ws, &b));
    settings(a, b);
    structure_and_assume(b);
    release_holds(b);
    real_order(b);
    recording(a);
    lazy(ws, b);
    resume(b);
    resume_budgeted_lazy(b);
    persistence(b);
    discrete_folds(b);
    Expr x = parse(a, "x");
    OK(verin_workspace_restart(ws));
    Value *v;
    assert(verin_structure(b, x, &v) == VERIN_USAGE_ERROR && !v);
    assert(verin_error_kind(verin_context_error(b)) == VERIN_ERROR_STALE_EXPRESSION);
    OK(verin_recorded_steps(a, &v));
    assert(length(v) == 0);
    verin_value_free(v);
    assert(parse(a, "x") != x && parse(a, "x") == parse(b, "x"));
    verin_context_free(a);
    verin_context_free(b);
    verin_workspace_free(ws);
    assert(verin_live_objects() == 0);
    puts("ok");
}
