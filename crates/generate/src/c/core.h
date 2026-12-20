#ifndef VERIN_H
#define VERIN_H

/*
 * Verin's C API (docs/design/c-api.md). Names and conventions are proposals
 * pending approval; no stability is promised yet.
 *
 * The contract every function relies on:
 *
 * - Object pointers (verin_workspace*, verin_context*, verin_value*, and
 *   const verin_error*) are NULL or live objects Verin returned and the
 *   program has not freed. NULL is always detected and reported.
 * - Other pointer arguments are NULL or valid for their documented use:
 *   reads of `length` bytes of text (or up to a NUL byte when the length is
 *   VERIN_NUL_TERMINATED), reads of `count` items, one write of a result.
 * - A context is used by one thread at a time. Only verin_context_cancel
 *   may be called from another thread (or a signal handler). Workspaces are
 *   shared: open one context per thread on the same workspace.
 *
 * Within the contract nothing crashes the program: NULL pointers, invalid
 * UTF-8, handles from another workspace, and bugs in Verin (panics) all
 * return error statuses.
 *
 * Ownership: expression handles are plain 64-bit values, never freed one by
 * one; they live as long as their workspace. Everything else Verin returns
 * is freed with the matching function: verin_workspace_free,
 * verin_context_free, verin_value_free, verin_text_free, verin_bytes_free.
 * Strings Verin returns are UTF-8 and NUL-terminated, with their byte length
 * written to an optional `length` argument. Borrowed strings (error text,
 * names) say how long they stay valid.
 *
 * Errors: every function that can fail returns a verin_status, VERIN_OK or
 * the error's category. The details of a failed call on a context are in
 * verin_context_error(ctx) until the next call on that context.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- Versions ---------------------------------------------------------- */

/* The ABI this header describes. Check at startup:
 * verin_abi_version() == VERIN_ABI_VERSION. */
#define VERIN_ABI_VERSION 1

uint32_t verin_abi_version(void);
/* The engine version, such as "0.1.0": a static string. */
const char* verin_version(void);

/* ---- Statuses and errors ---------------------------------------------- */

/* A status is 0 or the category of the error (a branch of the error tree). */
typedef int32_t verin_status;
#define VERIN_OK 0
#define VERIN_MATHEMATICAL_ERROR 1 /* the answer provably doesn't exist */
#define VERIN_NOT_FOUND 2          /* the engine couldn't find it; it may exist */
#define VERIN_CANCELLED 3      /* the call was cancelled */
#define VERIN_EVIDENCE_ERROR 4     /* the answer can't be vouched for as asked */
#define VERIN_USAGE_ERROR 5        /* a mistake in how something was called */
#define VERIN_INTERNAL_ERROR 6     /* a bug in Verin */
#define VERIN_INCOMPLETE 7         /* use the error information to inspect the unevaluated call */

/* The status's name ("UsageError"), or NULL: a static string. */
const char* verin_status_name(verin_status status);

/* Error kinds: the leaves of the error tree. kind / 100 is the category. */
#define VERIN_ERROR_UNDEFINED 101
/* 102 is reserved (retired NoLimit error). */
#define VERIN_ERROR_SINGULAR_MATRIX 103
#define VERIN_ERROR_NOT_DIAGONALIZABLE 104
#define VERIN_ERROR_SOLUTION_NOT_FOUND 201
#define VERIN_ERROR_INTEGRAL_NOT_FOUND 202
#define VERIN_ERROR_REWRITE_NOT_FOUND 203
/* 301 and 302 are reserved (retired resource-limit errors). */
#define VERIN_ERROR_CANCELLED 303
#define VERIN_ERROR_PRECISION_NOT_REACHED 401
#define VERIN_ERROR_INSUFFICIENT_EVIDENCE 402
#define VERIN_ERROR_NAME_CONFLICT 501
#define VERIN_ERROR_WORKSPACE_MISMATCH 502
#define VERIN_ERROR_STALE_EXPRESSION 503
#define VERIN_ERROR_SHAPE_MISMATCH 504
#define VERIN_ERROR_NOT_POLYNOMIAL 505
#define VERIN_ERROR_INVALID_ARGUMENT 506
#define VERIN_ERROR_UNKNOWN_NAME 507
#define VERIN_ERROR_INTERNAL_ERROR 600
#define VERIN_ERROR_INCOMPLETE 701
#define VERIN_ERROR_CLAIM_REFUTED 601

/* A failed call's error, owned by its context. Every accessor accepts NULL;
 * strings it returns are valid until the next call on the context. */
typedef struct verin_error verin_error;

verin_status verin_error_category(const verin_error* error);
int32_t verin_error_kind(const verin_error* error);
/* The kind's name, as in Python ("Undefined"): a static string. */
const char* verin_error_kind_name(const verin_error* error);
/* What went wrong and what to do next. */
const char* verin_error_message(const verin_error* error, size_t* length);
/* The name an UnknownName or NameConflict is about; NULL otherwise. */
const char* verin_error_name(const verin_error* error, size_t* length);
/* The parameter an InvalidArgument is about; NULL otherwise. */
const char* verin_error_parameter(const verin_error* error, size_t* length);
/* "Did you mean" suggestions of an UnknownName, closest first. */
size_t verin_error_suggestion_count(const verin_error* error);
const char* verin_error_suggestion(const verin_error* error, size_t index, size_t* length);

/* ---- Expressions ------------------------------------------------------- */

/* An expression: a plain 64-bit handle (workspace, generation, node).
 * Equal handles are equal expressions. 0 is never a valid handle. */
typedef uint64_t verin_expression;
#define VERIN_NO_EXPRESSION ((verin_expression)0)

/* Expressions an error carries; VERIN_NO_EXPRESSION when it has none. */
/* The failed condition of an Undefined, when known. */
verin_expression verin_error_condition(const verin_error* error);
/* The claim a ClaimRefuted refutes, and its counterexample if any. */
verin_expression verin_error_claim(const verin_error* error);
verin_expression verin_error_counterexample(const verin_error* error);

/* Three-valued answers. */
typedef int32_t verin_truth;
#define VERIN_FALSE 0
#define VERIN_TRUE 1
#define VERIN_UNKNOWN 2

/* A text argument's length when the text is NUL-terminated instead. */
#define VERIN_NUL_TERMINATED SIZE_MAX

/* ---- Workspaces and contexts ------------------------------------------ */

/* Holds every expression a session builds. Shared by its contexts: it lives
 * until it is freed and every context on it is freed. Once it is gone, its
 * handles are rejected as stale (VERIN_ERROR_STALE_EXPRESSION). */
typedef struct verin_workspace verin_workspace;
/* One thread's way into a workspace: the settings for its calls (limits),
 * cancellation, and the last error. */
typedef struct verin_context verin_context;

/* A new workspace, with the process's disk cache attached. */
verin_status verin_workspace_new(verin_workspace** result);
void verin_workspace_free(verin_workspace* workspace);

verin_status verin_context_new(const verin_workspace* workspace, verin_context** result);
/* Not while a call runs on it. */
void verin_context_free(verin_context* ctx);

/* The error of the last call on this context, or NULL if it succeeded. */
const verin_error* verin_context_error(const verin_context* ctx);

/* Limits for later calls on this context; 0 removes a limit. A call that
 * reaches one returns an incomplete result (or VERIN_INCOMPLETE when the
 * output cannot hold an expression). The time limit is in seconds;
 * memory_limit is the whole process's (sampled where calls check for
 * cancellation), memory_limit_engine the memory the engine tracks itself. */
/* generated limit setters */

/* Cancels the call running on this context, if any: it stops at its next
 * check and returns VERIN_CANCELLED (kind VERIN_ERROR_CANCELLED). Safe
 * from any thread and from a signal handler. Returns whether a call was
 * running. */
bool verin_context_cancel(verin_context* ctx);

/* Turns the disk cache on or off for the whole process (VERIN_CACHE=off in
 * the environment still wins). */
void verin_use_cache(bool enabled);

/* ---- Making expressions ----------------------------------------------- */

typedef struct verin_symbol_options {
    size_t size;             /* sizeof(verin_symbol_options), set by init */
    verin_expression domain; /* the set it belongs to; VERIN_NO_EXPRESSION: Complexes */
} verin_symbol_options;
void verin_symbol_options_init(verin_symbol_options* options);

/* The symbol with this name (options may be NULL for the defaults). One
 * name is one symbol; redefining it with another domain is NameConflict. */
verin_status verin_symbol(verin_context* ctx, const char* name, size_t name_length,
                          const verin_symbol_options* options, verin_expression* result);
verin_status verin_integer(verin_context* ctx, int64_t value, verin_expression* result);
/* An integer of any size, in decimal: an optional sign, then digits. */
verin_status verin_integer_from_text(verin_context* ctx, const char* text, size_t text_length,
                                     verin_expression* result);
/* numerator / denominator in lowest terms; a zero denominator is Undefined. */
verin_status verin_rational(verin_context* ctx, int64_t numerator, int64_t denominator,
                            verin_expression* result);
/* An integer expression's value, if it fits in 64 bits (else InvalidArgument). */
verin_status verin_integer_to_int64(verin_context* ctx, verin_expression expression,
                                    int64_t* result);

/* The arithmetic every binding offers as operators. */
verin_status verin_add(verin_context* ctx, verin_expression a, verin_expression b,
                       verin_expression* result);
verin_status verin_subtract(verin_context* ctx, verin_expression a, verin_expression b,
                            verin_expression* result);
verin_status verin_multiply(verin_context* ctx, verin_expression a, verin_expression b,
                            verin_expression* result);
verin_status verin_divide(verin_context* ctx, verin_expression a, verin_expression b,
                          verin_expression* result);
verin_status verin_power(verin_context* ctx, verin_expression a, verin_expression b,
                         verin_expression* result);
verin_status verin_negate(verin_context* ctx, verin_expression a, verin_expression* result);

/* The function `name` ("sin", "Interval", ...) applied to `count` arguments,
 * through construction (so sin(0) is 0). */
verin_status verin_construct(verin_context* ctx, const char* name, size_t name_length,
                             const verin_expression* arguments, size_t count,
                             verin_expression* result);

/* ---- Values ------------------------------------------------------------ */

/* An owned value, for arguments and results the typed functions don't spell
 * in C types (lists, mappings, certificates, optional values) and for the
 * generic entry point. Freed with verin_value_free. */
typedef struct verin_value verin_value;
#define VERIN_VALUE_EXPRESSION 1
#define VERIN_VALUE_BOOL 2
#define VERIN_VALUE_TRUTH 3
#define VERIN_VALUE_INTEGER 4
#define VERIN_VALUE_TEXT 5
#define VERIN_VALUE_LIST 6
#define VERIN_VALUE_CERTIFICATE 7
#define VERIN_VALUE_NOTHING 8

verin_value* verin_value_new_expression(verin_expression expression);
verin_value* verin_value_new_bool(bool value);
/* NULL for a number that is not a verin_truth. */
verin_value* verin_value_new_truth(verin_truth value);
verin_value* verin_value_new_integer(int64_t value);
/* The constructors below return VERIN_USAGE_ERROR (with no error object)
 * for invalid input. */
verin_status verin_value_new_integer_from_text(const char* text, size_t length,
                                               verin_value** result);
verin_status verin_value_new_text(const char* text, size_t length, verin_value** result);
/* An absent optional argument. */
verin_value* verin_value_new_nothing(void);
/* A list of copies of `items`: the program still frees its own. */
verin_status verin_value_new_list(const verin_value* const* items, size_t count,
                                  verin_value** result);
void verin_value_free(verin_value* value);

/* VERIN_VALUE_*, or 0 for NULL. */
int32_t verin_value_kind(const verin_value* value);
/* Each reader returns VERIN_USAGE_ERROR for another kind of value. */
verin_status verin_value_expression(const verin_value* value, verin_expression* result);
verin_status verin_value_bool(const verin_value* value, bool* result);
verin_status verin_value_truth(const verin_value* value, verin_truth* result);
/* An integer that fits in 64 bits. */
verin_status verin_value_integer(const verin_value* value, int64_t* result);
/* Text, or an integer in decimal: a copy, freed with verin_text_free. */
verin_status verin_value_text(const verin_value* value, char** result, size_t* length);
size_t verin_value_list_length(const verin_value* value);
/* Borrowed: valid while the list is; never freed on its own. NULL past the end. */
const verin_value* verin_value_list_item(const verin_value* value, size_t index);

/* A search record is a borrowed list row in incomplete_parts row[3].
 * Its text fields are method, outcome, and reason, in that order.
 * Use the ordinary value readers; its lifetime is that of the result list. */
typedef verin_value verin_attempt;

/* Serialized values: the VALU format (version 1) of docs/design/formats.md.
 * Expressions are written by structure and names, so the bytes mean the
 * same in every workspace and process. Bytes are freed with
 * verin_bytes_free. */
verin_status verin_value_serialize(verin_context* ctx, const verin_value* value,
                                   uint8_t** bytes, size_t* length);
verin_status verin_value_deserialize(verin_context* ctx, const uint8_t* bytes, size_t length,
                                     verin_value** result);

/* ---- Freeing and counting --------------------------------------------- */

void verin_text_free(char* text);
void verin_bytes_free(uint8_t* bytes);
/* How many objects the program holds and has not freed (workspaces,
 * contexts, values, text, bytes): 0 once everything is freed. */
uint64_t verin_live_objects(void);

/* Per-call caps. Include the corresponding flag to set a cap, including 0.
 * A missing cap inherits the enclosing context limit. */
#define VERIN_BUDGET_TIME 1u
#define VERIN_BUDGET_MEMORY 2u
typedef struct verin_call_budget {
    uint32_t flags;
    uint64_t time_nanoseconds;
    uint64_t memory_bytes;
} verin_call_budget;

/* ---- Every operation, by name ----------------------------------------- */

/* Calls the declared operation `name` with `count` arguments in declaration
 * order; options left off the end take their defaults. Arguments are checked
 * against the declared types (integers are accepted for expressions, integer
 * expressions for integers). An undeclared name is UnknownName with
 * suggestions. The result is a value. */
verin_status verin_operation_call(verin_context* ctx, const char* name, size_t name_length,
                                  const verin_value* const* arguments, size_t count,
                                  verin_value** result);

/* As above, with explicit per-call resource caps. NULL inherits the context's limits. */
verin_status verin_operation_call_budgeted(verin_context* ctx, const char* name, size_t name_length,
                                           const verin_value* const* arguments, size_t count,
                                           const verin_call_budget* budget, verin_value** result);

/* The declared operations, for wrapping Verin from another language. Names
 * and type spellings ("expression", "list[expression]",
 * "optional[choice[pretty, latex, code, pretty_ascii]]") are static strings; indexes past
 * the end give NULL or 0. */
size_t verin_declared_operation_count(void);
const char* verin_declared_operation_name(size_t operation, size_t* length);
const char* verin_declared_operation_result_type(size_t operation, size_t* length);
size_t verin_declared_operation_parameter_count(size_t operation);
const char* verin_declared_operation_parameter_name(size_t operation, size_t parameter, size_t* length);
const char* verin_declared_operation_parameter_type(size_t operation, size_t parameter, size_t* length);
/* The parameter's default as a new value, or NULL in result if it is required. */
verin_status verin_declared_operation_parameter_default(size_t operation, size_t parameter,
                                               verin_value** result);

/* Session settings and computation services. Counts are positive; minimum
 * evidence accepts only the three thresholds below or zero to clear.
 * One step cursor per context, closed by completion, step_close or context_free.
 * For VERIN_INCOMPLETE, error_resume returns the diagnostic expression. Pass it
 * to the incomplete-parts operation for its reasons and hints. Resume retries the original
 * invocation under the current limits, not by evaluating the diagnostic expression.
 * Value outputs are owned. Records are lists of [text key, value] pairs;
 * step yields a record with either "step" or "result". Save takes path and
 * length, labels (a record), include_cache, then the report output. Load into
 * a fresh workspace for isolation or an existing one to merge. */
/* generated session services */
