#include "verin.h"
#include <assert.h>
#include <libproc.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static uint64_t instructions(void) {
    struct rusage_info_v4 info;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&info))
        abort();
    return info.ri_instructions;
}
static verin_workspace *workspace;
static verin_context *ctx;
static verin_expression two, x, y, sum, product, radical, to_expand, expanded,
    subbed, seven, interval;
static verin_value *mapping;
static verin_numeric_options numeric;
static volatile unsigned keep;
static void ok(verin_status status) {
    if (status != VERIN_OK) {
        fprintf(stderr, "status %d\n", status);
        abort();
    }
}
static verin_value *single_mapping(verin_expression a, verin_expression b) {
    verin_value *ak = verin_value_new_expression(a),
                *bv = verin_value_new_expression(b), *pair, *all;
    ok(verin_value_new_list((const verin_value *const[]){ak, bv}, 2, &pair));
    ok(verin_value_new_list((const verin_value *const[]){pair}, 1, &all));
    verin_value_free(ak);
    verin_value_free(bv);
    verin_value_free(pair);
    return all;
}
static verin_expression parse(const char *source) {
    verin_expression result;
    ok(verin_parse(ctx, source, strlen(source), NULL, &result));
    return result;
}
enum expand_stage { CONSTRUCT, PUBLISH, OBSERVE };

static void expand_varying(enum expand_stage stage) {
    const int count = 10000;
    verin_expression last;
    uint64_t before = instructions();
    for (int k = 1; k <= count; k++) {
        verin_expression value, a, b, product, pending;
        ok(verin_integer(ctx, k, &value));
        ok(verin_add(ctx, x, value, &a));
        ok(verin_add(ctx, y, value, &b));
        ok(verin_multiply(ctx, a, b, &product));
        if (stage == CONSTRUCT) {
            last = product;
        } else {
            ok(verin_expand(ctx, product, NULL, &pending));
            if (stage == PUBLISH) {
                last = pending;
            } else {
                ok(verin_evaluate(ctx, pending, &last));
            }
        }
    }
    uint64_t after = instructions();
    if (stage == CONSTRUCT) ok(verin_expand(ctx, last, NULL, &last));
    if (stage != OBSERVE) ok(verin_evaluate(ctx, last, &last));
    assert(last == parse("x*y + 10000*x + 10000*y + 100000000"));
    printf("%.3f\n", (double)(after - before) / count);
}
static void one(const char *name, unsigned loops, int check) {
    verin_expression out = 0;
    char *text;
    size_t len;
#define CASE(n, ...)                                                           \
    if (!strcmp(name, #n)) {                                                   \
        for (unsigned i = 0; i < loops; ++i) {                                 \
            __VA_ARGS__;                                                       \
        }                                                                      \
        return;                                                                \
    }
    CASE(loop, keep = i)
    CASE(workspace, verin_workspace * created;
         ok(verin_workspace_new(&created)); verin_workspace_free(created))
    CASE(context, verin_context * created;
         ok(verin_context_new(workspace, &created));
         verin_context_free(created))
    CASE(integer, ok(verin_integer(ctx, 7, &out));
         if (check) assert(out == seven))
    CASE(symbol, ok(verin_symbol(ctx, "x", 1, NULL, &out));
         if (check) assert(out == x))
    CASE(construct, ok(verin_construct(ctx, "sqrt", 4, &two, 1, &out));
         if (check) assert(out == radical))
    CASE(add, ok(verin_add(ctx, x, y, &out)); if (check) assert(out == sum))
    CASE(mul, ok(verin_multiply(ctx, x, y, &out));
         if (check) assert(out == product))
    CASE(
        expand, ok(verin_expand(ctx, to_expand, NULL, &out)); if (check) {
            ok(verin_evaluate(ctx, out, &out));
            assert(out == expanded);
        })
    CASE(expand_observed, ok(verin_expand(ctx, to_expand, NULL, &out));
         ok(verin_evaluate(ctx, out, &out)); if (check) assert(out == expanded))
    CASE(subs, ok(verin_substitute(ctx, sum, mapping, NULL, &out));
         if (check) assert(out == subbed))
    CASE(
        numeric, ok(verin_numeric(ctx, radical, &numeric, &out)); if (check) {
            ok(verin_enclosure(ctx, out, NULL, &out));
            assert(out == interval);
        })
    CASE(print, ok(verin_to_text(ctx, sum, NULL, &text, &len));
         if (check) assert(!strcmp(text, "x + y")); verin_text_free(text))
    abort();
}
int main(int argc, char **argv) {
    assert(argc >= 2);
    verin_use_cache(false);
    ok(verin_workspace_new(&workspace));
    ok(verin_context_new(workspace, &ctx));
    ok(verin_symbol(ctx, "x", 1, NULL, &x));
    ok(verin_symbol(ctx, "y", 1, NULL, &y));
    ok(verin_integer(ctx, 7, &seven));
    ok(verin_add(ctx, x, y, &sum));
    ok(verin_multiply(ctx, x, y, &product));
    ok(verin_add(ctx, seven, y, &subbed));
    mapping = single_mapping(x, seven);
    verin_expression one_value, x1;
    ok(verin_integer(ctx, 1, &one_value));
    ok(verin_integer(ctx, 2, &two));
    ok(verin_add(ctx, x, one_value, &x1));
    ok(verin_multiply(ctx, sum, x1, &to_expand));
    ok(verin_construct(ctx, "sqrt", 4, &two, 1, &radical));
    verin_numeric_options_init(&numeric);
    numeric.digits = verin_value_new_integer(15);
    expanded = parse("x*x + x*y + x + y");
    interval = parse("Interval(101904826760412361/72057594037927936, "
                     "407619307041649445/288230376151711744, false, false)");
    if (!strcmp(argv[1], "expand_varying")) {
        expand_varying(OBSERVE);
    } else if (!strcmp(argv[1], "expand_varying_construct")) {
        expand_varying(CONSTRUCT);
    } else if (!strcmp(argv[1], "expand_varying_publish")) {
        expand_varying(PUBLISH);
    } else {
        one(argv[1], 1, 1);
        unsigned loops =
            argc > 2 ? (unsigned)strtoul(argv[2], NULL, 10) : 10000;
        one(argv[1], loops / 5, 0);
        for (int i = 0; i < 9; ++i) {
            uint64_t before = instructions();
            one(argv[1], loops, 0);
            uint64_t after = instructions();
            printf("%.3f\n", (double)(after - before) / loops);
        }
    }
    verin_value_free((verin_value *)numeric.digits);
    verin_value_free(mapping);
    verin_context_free(ctx);
    verin_workspace_free(workspace);
    assert(!verin_live_objects());
}
