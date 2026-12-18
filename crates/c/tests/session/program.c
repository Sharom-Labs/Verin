/* Contract exerciser. Only this translation unit sees the proposals. */
#include "cedar.h"
#include "generated/services.inc"
#include <assert.h>
#include <stdio.h>
#include <string.h>

#define OK(call) assert((call) == CEDAR_OK)
#define N CEDAR_NUL_TERMINATED
#define item cedar_value_list_item
#define length cedar_value_list_length
typedef cedar_expression Expr;
typedef cedar_value Value;
typedef cedar_context Context;

static Expr parse(Context *ctx, const char *text) {
    Expr e;
    OK(cedar_parse(ctx, text, N, NULL, &e));
    return e;
}

static bool equal(const Value *v, const char *expected) {
    char *data;
    size_t n;
    OK(cedar_value_text(v, &data, &n));
    bool same = n == strlen(expected) && !memcmp(data, expected, n);
    cedar_text_free(data);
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
    OK(cedar_value_integer(v, &n));
    return n;
}

static Expr expression(const Value *v) {
    Expr e;
    OK(cedar_value_expression(v, &e));
    return e;
}

static void settings(Context *ctx, Context *other) {
    Value *v;
    OK(cedar_context_set_digits(ctx, 50));
    OK(cedar_context_settings(ctx, &v));
    assert(integer(field(v, "bits")) == 167);
    cedar_value_free(v);
    OK(cedar_context_set_bits(ctx, 80));
    OK(cedar_context_set_threads(ctx, 1));
    OK(cedar_context_set_rounding(ctx, CEDAR_ROUNDING_TOWARD_ZERO));
    OK(cedar_context_set_recording(ctx, true));
    OK(cedar_context_set_minimum_evidence(ctx, CEDAR_MINIMUM_EVIDENCE_CEDAR_PROVED));
    OK(cedar_context_set_time_limit(ctx, 2.5));
    OK(cedar_context_set_memory_limit_engine(ctx, 50000000));
    OK(cedar_context_set_memory_limit(ctx, 5000000000ULL));
    assert(cedar_context_set_rounding(ctx, -1) == CEDAR_USAGE_ERROR);
    assert(!strcmp(cedar_error_parameter(cedar_context_error(ctx), NULL), "rounding"));
    assert(cedar_context_set_threads(ctx, 0) == CEDAR_USAGE_ERROR);
    assert(cedar_context_set_time_limit(ctx, -1) == CEDAR_USAGE_ERROR);
    assert(!strcmp(cedar_error_parameter(cedar_context_error(ctx), NULL), "time_limit"));
    OK(cedar_context_settings(ctx, &v));
    assert(!cedar_context_error(ctx));
    assert(integer(field(v, "bits")) == 80 && integer(field(v, "threads")) == 1);
    assert(equal(field(v, "rounding"), "toward_zero"));
    assert(equal(field(v, "minimum_evidence"), "cedar_proved"));
    bool flag;
    OK(cedar_value_bool(field(v, "recording"), &flag));
    assert(flag && equal(field(v, "time_limit"), "2.5"));
    assert(integer(field(v, "memory_limit_engine")) == 50000000);
    assert(integer(field(v, "memory_limit")) == 5000000000LL);
    cedar_value_free(v);
    OK(cedar_context_settings(other, &v));
    assert(integer(field(v, "bits")) == 53);
    cedar_value_free(v);
    OK(cedar_context_set_time_limit(ctx, 0));
    OK(cedar_context_set_memory_limit(ctx, 0));
    OK(cedar_context_set_memory_limit_engine(ctx, 0));
}

static void structure_and_assume(Context *ctx) {
    Expr x = parse(ctx, "x"), root = parse(ctx, "sqrt(x^2)"), condition, guarded;
    Value *v, *head;
    OK(cedar_structure(ctx, parse(ctx, "sin(x)"), &v));
    assert(equal(field(v, "kind"), "call"));
    assert(expression(item(field(v, "arguments"), 0)) == x);
    OK(cedar_structure(ctx, expression(field(v, "head")), &head));
    assert(equal(field(field(head, "atom"), "name"), "sin"));
    cedar_value_free(head);
    cedar_value_free(v);
    OK(cedar_structure(ctx, x, &v));
    assert(equal(field(field(v, "atom"), "name"), "x"));
    cedar_value_free(v);
    OK(cedar_structure(ctx, parse(ctx, "-6/14"), &v));
    assert(integer(field(field(v, "atom"), "numerator")) == -3);
    assert(integer(field(field(v, "atom"), "denominator")) == 7);
    cedar_value_free(v);
    OK(cedar_greater_than(ctx, x, parse(ctx, "0"), NULL, &condition));
    OK(cedar_assume(ctx, root, condition, NULL, &guarded));
    OK(cedar_structure(ctx, guarded, &v));
    assert(equal(field(v, "kind"), "guarded"));
    assert(expression(item(field(v, "arguments"), 0)) == x);
    assert(expression(item(field(v, "arguments"), 1)) == condition);
    cedar_value_free(v);
    assert(parse(ctx, "sqrt(x^2)") == root && root != x);
}

static void recording(Context *ctx) {
    Expr input = parse(ctx, "(x+1)^3"), answer;
    OK(cedar_expand(ctx, input, NULL, &answer));
    Value *steps, *cert, *data;
    OK(cedar_recorded_steps(ctx, &steps));
    assert(length(steps) > 0);
    const Value *last = item(steps, length(steps)-1);
    assert(equal(field(last, "operation"), "expand"));
    assert(expression(item(field(last, "inputs"), 0)) == input);
    assert(expression(field(last, "output")) == answer);
    assert(cedar_certificate_fields(ctx, steps, &data) == CEDAR_USAGE_ERROR && !data);
    OK(cedar_certificate(ctx, answer, &cert));
    assert(cedar_value_kind(cert) == CEDAR_VALUE_CERTIFICATE);
    OK(cedar_certificate_fields(ctx, cert, &data));
    cedar_value_free(cert);
    assert(expression(field(data, "claim")) != CEDAR_NO_EXPRESSION);
    assert(integer(field(data, "version")) > 0);
    assert(field(data, "payload") && field(data, "cites") && field(data, "kind"));
    cedar_value_free(data);
    cedar_value_free(steps);
    OK(cedar_context_set_recording(ctx, false));
    OK(cedar_context_set_minimum_evidence(ctx, 0));
}

static void lazy(cedar_workspace *ws, Context *ctx) {
    Expr input = parse(ctx, "(x+2)^4"), pending, expected, forced;
    OK(cedar_expand(ctx, input, NULL, &expected));
    OK(cedar_expand_lazy(ctx, input, NULL, &pending));
    Value *v;
    OK(cedar_structure(ctx, pending, &v));
    assert(equal(field(v, "kind"), "pending"));
    cedar_value_free(v);
    size_t count = 0;
    for (;;) {
        OK(cedar_step(ctx, pending, &v));
        if (field(v, "result")) break;
        assert(field(field(v, "step"), "kind"));
        assert(cedar_workspace_restart(ws) == CEDAR_USAGE_ERROR);
        cedar_value_free(v);
        assert(++count < 1000);
    }
    assert(count > 0 && expression(field(v, "result")) == expected);
    cedar_value_free(v);
    OK(cedar_evaluate(ctx, pending, &forced));
    assert(forced == expected);
    OK(cedar_expand_lazy(ctx, parse(ctx, "(x+3)^4"), NULL, &pending));
    OK(cedar_step(ctx, pending, &v));
    assert(field(v, "step"));
    cedar_value_free(v);
    OK(cedar_step_close(ctx));
    OK(cedar_expand_lazy(ctx, parse(ctx, "(x+4)^4"), NULL, &pending));
    OK(cedar_context_set_memory_limit_engine(ctx, 1));
    assert(cedar_step(ctx, pending, &v) == CEDAR_LIMIT_REACHED && !v);
    assert(cedar_error_resume(cedar_context_error(ctx)) == pending);
    OK(cedar_context_set_memory_limit_engine(ctx, 0));
    OK(cedar_resume(ctx, &v));
    OK(cedar_expand(ctx, parse(ctx, "(x+4)^4"), NULL, &expected));
    assert(expression(v) == expected);
    cedar_value_free(v);
}

static void resume(Context *ctx) {
    Expr input = parse(ctx, "(x+5)^5"), pending, out = input;
    OK(cedar_expand_lazy(ctx, input, NULL, &pending));
    /* A list result must stay a list, not an invalid pending expression. */
    Value *symbols;
    OK(cedar_context_set_memory_limit_engine(ctx, 1));
    assert(cedar_free_symbols(ctx, input, NULL, &symbols) == CEDAR_LIMIT_REACHED && !symbols);
    assert(!cedar_error_resume(cedar_context_error(ctx)));
    OK(cedar_context_set_memory_limit_engine(ctx, 0));
    OK(cedar_resume(ctx, &symbols));
    assert(length(symbols) == 1 && expression(item(symbols, 0)) == parse(ctx, "x"));
    cedar_value_free(symbols);
    for (int lazy_call = 0; lazy_call < 2; ++lazy_call) {
        Value *v;
        OK(cedar_context_set_memory_limit_engine(ctx, 1));
        cedar_status status = lazy_call ? cedar_evaluate(ctx, pending, &out)
                                       : cedar_expand(ctx, input, NULL, &out);
        assert(status == CEDAR_LIMIT_REACHED && !out);
        assert(cedar_error_kind(cedar_context_error(ctx)) == CEDAR_ERROR_MEMORY_LIMIT_REACHED);
        Expr retry = cedar_error_resume(cedar_context_error(ctx));
        assert(retry == pending);
        assert(cedar_resume(ctx, &v) == CEDAR_LIMIT_REACHED && !v);
        OK(cedar_context_set_memory_limit_engine(ctx, 0));
        OK(cedar_resume(ctx, &v));
        OK(cedar_expand(ctx, input, NULL, &out));
        assert(expression(v) == out);
        cedar_value_free(v);
        assert(cedar_resume(ctx, &v) == CEDAR_USAGE_ERROR && !v);
        if (lazy_call) {
            Expr saved;
            OK(cedar_evaluate(ctx, retry, &saved));
            assert(saved == out);
        }
    }
}

static void persistence(Context *ctx) {
    const char *path = "session.work";
    Expr pending;
    OK(cedar_expand_lazy(ctx, parse(ctx, "(x+1)^2"), NULL, &pending));
    Value *name, *e = cedar_value_new_expression(pending), *pair, *labels, *report;
    OK(cedar_value_new_text("poly", N, &name));
    OK(cedar_value_new_list((const Value*[]){name,e}, 2, &pair));
    OK(cedar_value_new_list((const Value*[]){pair}, 1, &labels));
    OK(cedar_context_set_memory_limit_engine(ctx, 1));
    assert(cedar_save(ctx, path, N, labels, false, &report) == CEDAR_LIMIT_REACHED && !report);
    cedar_value_free(labels);
    OK(cedar_context_set_memory_limit_engine(ctx, 0));
    OK(cedar_resume(ctx, &report));
    assert(equal(item(field(report, "captured"), 0), "poly"));
    cedar_value_free(report);
    cedar_value_free(pair);
    cedar_value_free(name);
    cedar_value_free(e);
    cedar_workspace *other;
    Context *fresh;
    OK(cedar_workspace_new(&other));
    OK(cedar_context_new(other, &fresh));
    Value *loaded;
    cedar_symbol_options options;
    cedar_symbol_options_init(&options);
    options.domain = parse(fresh, "Reals");
    Expr real_x;
    OK(cedar_symbol(fresh, "x", N, &options, &real_x));
    assert(cedar_load_into(fresh, path, N, &loaded) == CEDAR_USAGE_ERROR && !loaded);
    assert(cedar_error_kind(cedar_context_error(fresh)) == CEDAR_ERROR_NAME_CONFLICT);
    OK(cedar_workspace_restart(other));
    cedar_workspace_free(other);
    OK(cedar_load_into(fresh, path, N, &loaded));
    assert(expression(field(field(loaded, "items"), "poly")) == parse(fresh, "x^2+2*x+1"));
    assert(field(loaded, "engine_version") && field(loaded, "saved_at"));
    cedar_value_free(loaded);
    cedar_context_free(fresh);
    assert(remove(path) == 0);
    assert(cedar_load_into(ctx, path, N, &loaded) == CEDAR_USAGE_ERROR && !loaded);
}

int main(void) {
    cedar_workspace *ws;
    Context *a, *b;
    OK(cedar_workspace_new(&ws));
    OK(cedar_context_new(ws, &a));
    OK(cedar_context_new(ws, &b));
    settings(a, b);
    structure_and_assume(b);
    recording(a);
    lazy(ws, b);
    resume(b);
    persistence(b);
    Expr x = parse(a, "x");
    OK(cedar_workspace_restart(ws));
    Value *v;
    assert(cedar_structure(b, x, &v) == CEDAR_USAGE_ERROR && !v);
    assert(cedar_error_kind(cedar_context_error(b)) == CEDAR_ERROR_STALE_EXPRESSION);
    OK(cedar_recorded_steps(a, &v));
    assert(length(v) == 0);
    cedar_value_free(v);
    assert(parse(a, "x") != x && parse(a, "x") == parse(b, "x"));
    cedar_context_free(a);
    cedar_context_free(b);
    cedar_workspace_free(ws);
    assert(cedar_live_objects() == 0);
    puts("ok");
}
