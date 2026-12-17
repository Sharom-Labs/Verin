#ifndef CEDAR_H
#define CEDAR_H

/*
 * Cedar's C API (docs/design/c-api.md). Names and conventions are proposals
 * pending approval; no stability is promised yet.
 *
 * The contract every function relies on:
 *
 * - Object pointers (cedar_workspace*, cedar_context*, cedar_value*, and
 *   const cedar_error*) are NULL or live objects Cedar returned and the
 *   program has not freed. NULL is always detected and reported.
 * - Other pointer arguments are NULL or valid for their documented use:
 *   reads of `length` bytes of text (or up to a NUL byte when the length is
 *   CEDAR_NUL_TERMINATED), reads of `count` items, one write of a result.
 * - A context is used by one thread at a time. Only cedar_context_cancel
 *   may be called from another thread (or a signal handler). Workspaces are
 *   shared: open one context per thread on the same workspace.
 *
 * Within the contract nothing crashes the program: NULL pointers, invalid
 * UTF-8, handles from another workspace, and bugs in Cedar (panics) all
 * return error statuses.
 *
 * Ownership: expression handles are plain 64-bit values, never freed one by
 * one; they live as long as their workspace. Everything else Cedar returns
 * is freed with the matching function: cedar_workspace_free,
 * cedar_context_free, cedar_value_free, cedar_text_free, cedar_bytes_free.
 * Strings Cedar returns are UTF-8 and NUL-terminated, with their byte length
 * written to an optional `length` argument. Borrowed strings (error text,
 * names) say how long they stay valid.
 *
 * Errors: every function that can fail returns a cedar_status, CEDAR_OK or
 * the error's category. The details of a failed call on a context are in
 * cedar_context_error(ctx) until the next call on that context.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ---- Versions ---------------------------------------------------------- */

/* The ABI this header describes. Check at startup:
 * cedar_abi_version() == CEDAR_ABI_VERSION. */
#define CEDAR_ABI_VERSION 1

uint32_t cedar_abi_version(void);
/* The engine version, such as "0.1.0": a static string. */
const char* cedar_version(void);

/* ---- Statuses and errors ---------------------------------------------- */

/* A status is 0 or the category of the error (a branch of the error tree). */
typedef int32_t cedar_status;
#define CEDAR_OK 0
#define CEDAR_MATHEMATICAL_ERROR 1 /* the answer provably doesn't exist */
#define CEDAR_NOT_FOUND 2          /* the engine couldn't find it; it may exist */
#define CEDAR_LIMIT_REACHED 3      /* a resource ran out, or the call was cancelled */
#define CEDAR_EVIDENCE_ERROR 4     /* the answer can't be vouched for as asked */
#define CEDAR_USAGE_ERROR 5        /* a mistake in how something was called */
#define CEDAR_INTERNAL_ERROR 6     /* a bug in Cedar */

/* The status's name ("UsageError"), or NULL: a static string. */
const char* cedar_status_name(cedar_status status);

/* Error kinds: the leaves of the error tree. kind / 100 is the category. */
#define CEDAR_ERROR_UNDEFINED 101
#define CEDAR_ERROR_NO_LIMIT 102
#define CEDAR_ERROR_SINGULAR_MATRIX 103
#define CEDAR_ERROR_NOT_DIAGONALIZABLE 104
#define CEDAR_ERROR_SOLUTION_NOT_FOUND 201
#define CEDAR_ERROR_INTEGRAL_NOT_FOUND 202
#define CEDAR_ERROR_REWRITE_NOT_FOUND 203
#define CEDAR_ERROR_TIME_LIMIT_REACHED 301
#define CEDAR_ERROR_MEMORY_LIMIT_REACHED 302
#define CEDAR_ERROR_CANCELLED 303
#define CEDAR_ERROR_PRECISION_NOT_REACHED 401
#define CEDAR_ERROR_INSUFFICIENT_EVIDENCE 402
#define CEDAR_ERROR_NAME_CONFLICT 501
#define CEDAR_ERROR_WORKSPACE_MISMATCH 502
#define CEDAR_ERROR_STALE_EXPRESSION 503
#define CEDAR_ERROR_SHAPE_MISMATCH 504
#define CEDAR_ERROR_NOT_POLYNOMIAL 505
#define CEDAR_ERROR_INVALID_ARGUMENT 506
#define CEDAR_ERROR_UNKNOWN_NAME 507
#define CEDAR_ERROR_INTERNAL_ERROR 600
#define CEDAR_ERROR_CLAIM_REFUTED 601

/* A failed call's error, owned by its context. Every accessor accepts NULL;
 * strings it returns are valid until the next call on the context. */
typedef struct cedar_error cedar_error;

cedar_status cedar_error_category(const cedar_error* error);
int32_t cedar_error_kind(const cedar_error* error);
/* The kind's name, as in Python ("Undefined"): a static string. */
const char* cedar_error_kind_name(const cedar_error* error);
/* What went wrong and what to do next. */
const char* cedar_error_message(const cedar_error* error, size_t* length);
/* The name an UnknownName or NameConflict is about; NULL otherwise. */
const char* cedar_error_name(const cedar_error* error, size_t* length);
/* The parameter an InvalidArgument is about; NULL otherwise. */
const char* cedar_error_parameter(const cedar_error* error, size_t* length);
/* "Did you mean" suggestions of an UnknownName, closest first. */
size_t cedar_error_suggestion_count(const cedar_error* error);
const char* cedar_error_suggestion(const cedar_error* error, size_t index, size_t* length);

/* ---- Expressions ------------------------------------------------------- */

/* An expression: a plain 64-bit handle (workspace, generation, node).
 * Equal handles are equal expressions. 0 is never a valid handle. */
typedef uint64_t cedar_expression;
#define CEDAR_NO_EXPRESSION ((cedar_expression)0)

/* Expressions an error carries; CEDAR_NO_EXPRESSION when it has none. */
/* The failed condition of an Undefined, when known. */
cedar_expression cedar_error_condition(const cedar_error* error);
/* The claim a ClaimRefuted refutes, and its counterexample if any. */
cedar_expression cedar_error_claim(const cedar_error* error);
cedar_expression cedar_error_counterexample(const cedar_error* error);

/* Three-valued answers. */
typedef int32_t cedar_truth;
#define CEDAR_FALSE 0
#define CEDAR_TRUE 1
#define CEDAR_UNKNOWN 2

/* A text argument's length when the text is NUL-terminated instead. */
#define CEDAR_NUL_TERMINATED SIZE_MAX

/* ---- Workspaces and contexts ------------------------------------------ */

/* Holds every expression a session builds. Shared by its contexts: it lives
 * until it is freed and every context on it is freed. Once it is gone, its
 * handles are rejected as stale (CEDAR_ERROR_STALE_EXPRESSION). */
typedef struct cedar_workspace cedar_workspace;
/* One thread's way into a workspace: the settings for its calls (limits),
 * cancellation, and the last error. */
typedef struct cedar_context cedar_context;

/* A new workspace, with the process's disk cache attached. */
cedar_status cedar_workspace_new(cedar_workspace** result);
void cedar_workspace_free(cedar_workspace* workspace);

cedar_status cedar_context_new(const cedar_workspace* workspace, cedar_context** result);
/* Not while a call runs on it. */
void cedar_context_free(cedar_context* ctx);

/* The error of the last call on this context, or NULL if it succeeded. */
const cedar_error* cedar_context_error(const cedar_context* ctx);

/* Limits for later calls on this context; 0 removes a limit. A call that
 * reaches one returns CEDAR_LIMIT_REACHED. The time limit is in seconds;
 * memory_limit is the whole process's (sampled where calls check for
 * cancellation), memory_limit_engine the memory the engine tracks itself. */
cedar_status cedar_context_set_time_limit(cedar_context* ctx, double seconds);
cedar_status cedar_context_set_memory_limit(cedar_context* ctx, uint64_t bytes);
cedar_status cedar_context_set_memory_limit_engine(cedar_context* ctx, uint64_t bytes);

/* Cancels the call running on this context, if any: it stops at its next
 * check and returns CEDAR_LIMIT_REACHED (kind CEDAR_ERROR_CANCELLED). Safe
 * from any thread and from a signal handler. Returns whether a call was
 * running. */
bool cedar_context_cancel(cedar_context* ctx);

/* Turns the disk cache on or off for the whole process (CEDAR_CACHE=off in
 * the environment still wins). */
void cedar_use_cache(bool enabled);

/* ---- Making expressions ----------------------------------------------- */

typedef struct cedar_symbol_options {
    size_t size;             /* sizeof(cedar_symbol_options), set by init */
    cedar_expression domain; /* the set it belongs to; CEDAR_NO_EXPRESSION: Complexes */
} cedar_symbol_options;
void cedar_symbol_options_init(cedar_symbol_options* options);

/* The symbol with this name (options may be NULL for the defaults). One
 * name is one symbol; redefining it with another domain is NameConflict. */
cedar_status cedar_symbol(cedar_context* ctx, const char* name, size_t name_length,
                          const cedar_symbol_options* options, cedar_expression* result);
cedar_status cedar_integer(cedar_context* ctx, int64_t value, cedar_expression* result);
/* An integer of any size, in decimal: an optional sign, then digits. */
cedar_status cedar_integer_from_text(cedar_context* ctx, const char* text, size_t text_length,
                                     cedar_expression* result);
/* numerator / denominator in lowest terms; a zero denominator is Undefined. */
cedar_status cedar_rational(cedar_context* ctx, int64_t numerator, int64_t denominator,
                            cedar_expression* result);
/* An integer expression's value, if it fits in 64 bits (else InvalidArgument). */
cedar_status cedar_integer_to_int64(cedar_context* ctx, cedar_expression expression,
                                    int64_t* result);

/* The arithmetic every binding offers as operators. */
cedar_status cedar_add(cedar_context* ctx, cedar_expression a, cedar_expression b,
                       cedar_expression* result);
cedar_status cedar_subtract(cedar_context* ctx, cedar_expression a, cedar_expression b,
                            cedar_expression* result);
cedar_status cedar_multiply(cedar_context* ctx, cedar_expression a, cedar_expression b,
                            cedar_expression* result);
cedar_status cedar_divide(cedar_context* ctx, cedar_expression a, cedar_expression b,
                          cedar_expression* result);
cedar_status cedar_power(cedar_context* ctx, cedar_expression a, cedar_expression b,
                         cedar_expression* result);
cedar_status cedar_negate(cedar_context* ctx, cedar_expression a, cedar_expression* result);

/* The function `name` ("sin", "Interval", ...) applied to `count` arguments,
 * through construction (so sin(0) is 0). */
cedar_status cedar_construct(cedar_context* ctx, const char* name, size_t name_length,
                             const cedar_expression* arguments, size_t count,
                             cedar_expression* result);

/* ---- Values ------------------------------------------------------------ */

/* An owned value, for arguments and results the typed functions don't spell
 * in C types (lists, mappings, certificates, optional values) and for the
 * generic entry point. Freed with cedar_value_free. */
typedef struct cedar_value cedar_value;
#define CEDAR_VALUE_EXPRESSION 1
#define CEDAR_VALUE_BOOL 2
#define CEDAR_VALUE_TRUTH 3
#define CEDAR_VALUE_INTEGER 4
#define CEDAR_VALUE_TEXT 5
#define CEDAR_VALUE_LIST 6
#define CEDAR_VALUE_CERTIFICATE 7
#define CEDAR_VALUE_NOTHING 8

cedar_value* cedar_value_new_expression(cedar_expression expression);
cedar_value* cedar_value_new_bool(bool value);
/* NULL for a number that is not a cedar_truth. */
cedar_value* cedar_value_new_truth(cedar_truth value);
cedar_value* cedar_value_new_integer(int64_t value);
/* The constructors below return CEDAR_USAGE_ERROR (with no error object)
 * for invalid input. */
cedar_status cedar_value_new_integer_from_text(const char* text, size_t length,
                                               cedar_value** result);
cedar_status cedar_value_new_text(const char* text, size_t length, cedar_value** result);
/* An absent optional argument. */
cedar_value* cedar_value_new_nothing(void);
/* A list of copies of `items`: the program still frees its own. */
cedar_status cedar_value_new_list(const cedar_value* const* items, size_t count,
                                  cedar_value** result);
void cedar_value_free(cedar_value* value);

/* CEDAR_VALUE_*, or 0 for NULL. */
int32_t cedar_value_kind(const cedar_value* value);
/* Each reader returns CEDAR_USAGE_ERROR for another kind of value. */
cedar_status cedar_value_expression(const cedar_value* value, cedar_expression* result);
cedar_status cedar_value_bool(const cedar_value* value, bool* result);
cedar_status cedar_value_truth(const cedar_value* value, cedar_truth* result);
/* An integer that fits in 64 bits. */
cedar_status cedar_value_integer(const cedar_value* value, int64_t* result);
/* Text, or an integer in decimal: a copy, freed with cedar_text_free. */
cedar_status cedar_value_text(const cedar_value* value, char** result, size_t* length);
size_t cedar_value_list_length(const cedar_value* value);
/* Borrowed: valid while the list is; never freed on its own. NULL past the end. */
const cedar_value* cedar_value_list_item(const cedar_value* value, size_t index);

/* Serialized values: the VALU format (version 1) of docs/design/formats.md.
 * Expressions are written by structure and names, so the bytes mean the
 * same in every workspace and process. Bytes are freed with
 * cedar_bytes_free. */
cedar_status cedar_value_serialize(cedar_context* ctx, const cedar_value* value,
                                   uint8_t** bytes, size_t* length);
cedar_status cedar_value_deserialize(cedar_context* ctx, const uint8_t* bytes, size_t length,
                                     cedar_value** result);

/* ---- Freeing and counting --------------------------------------------- */

void cedar_text_free(char* text);
void cedar_bytes_free(uint8_t* bytes);
/* How many objects the program holds and has not freed (workspaces,
 * contexts, values, text, bytes): 0 once everything is freed. */
uint64_t cedar_live_objects(void);

/* ---- Every operation, by name ----------------------------------------- */

/* Calls the declared operation `name` with `count` arguments in declaration
 * order; options left off the end take their defaults. Arguments are checked
 * against the declared types (integers are accepted for expressions, integer
 * expressions for integers). An undeclared name is UnknownName with
 * suggestions. The result is a value. */
cedar_status cedar_operation_call(cedar_context* ctx, const char* name, size_t name_length,
                                  const cedar_value* const* arguments, size_t count,
                                  cedar_value** result);

/* The declared operations, for wrapping Cedar from another language. Names
 * and type spellings ("expression", "list[expression]",
 * "optional[choice[pretty, latex, code]]") are static strings; indexes past
 * the end give NULL or 0. */
size_t cedar_declared_operation_count(void);
const char* cedar_declared_operation_name(size_t operation, size_t* length);
const char* cedar_declared_operation_result_type(size_t operation, size_t* length);
size_t cedar_declared_operation_parameter_count(size_t operation);
const char* cedar_declared_operation_parameter_name(size_t operation, size_t parameter, size_t* length);
const char* cedar_declared_operation_parameter_type(size_t operation, size_t parameter, size_t* length);
/* The parameter's default as a new value, or NULL in result if it is required. */
cedar_status cedar_declared_operation_parameter_default(size_t operation, size_t parameter,
                                               cedar_value** result);
