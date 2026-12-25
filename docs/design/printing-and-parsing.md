# Printing and parsing

Approved 2026-12-16 unless noted.

## Printing

- `str(e)`: readable one-line Unicode, `x² + π·√2 + 1/2`. Greek names print as
  letters, and underscores as subscripts (`x_1` prints as x₁). Floats and
  Approximations show decimal digits, with `…` when abbreviated; see
  [Numbers](numbers.md#display-and-reconstruction-approved-2026-12-18).
- `repr(e)`: readable, exact Python, such as `sin(x)**2/(x + 1)`, writing
  `Rational(1, 2)` only where Python would otherwise see a float. Never
  abbreviated; `eval(repr(e)) == e` with your names in scope. Holds, guards,
  and decorations all have readable exact spellings
  (`Integer(1).assume(x.not_equal_to(0))`). A pending value is forced by
  `repr`. A workspace name that would shadow a registered head or a code
  helper uses its constructor: `cos(Symbol("cos"))`. Everything `repr`
  prints parses back as Python code.
- `e.to_python()`: a self-contained script, including the symbol
  declarations, that runs in a fresh session. `exec(e.to_python(), names)`
  puts the exact value in `names["result"]`. It forces a pending value.
- `e.to_latex()`: LaTeX source.
- `e.print(form)`: prints and returns `e` unchanged, so it fits anywhere in a
  chain. Forms: the one-line form (default), `"pretty"` (2-D layout),
  `"pretty_ascii"` (the same layout in ASCII only, approved 2026-12-19; chosen
  explicitly, never by automatic fallback; display only, no parser),
  `"latex"`, and `"code"`.
- marimo shows typeset math.
- Piecewise values print with `otherwise=`:
  `Piecewise((1, x.not_equal_to(0)), otherwise=0)`.
- Printing speed is a first-class performance target.

## Parsing

`Expression.parse(text)` reads math text, not Python code.

- **Exact round-tripping is a tested property of `repr`, not `str`.**
  `Expression.parse` accepts the math notation below, but `str` can omit
  holds and show rounded digits. Bare decimal literals are rejected rather
  than silently changing their meaning.
- **Names resolve in the workspace:** an existing symbol is reused; an unknown
  bare name becomes a new symbol with the default domain; an unknown call
  raises with a suggestion.
- **Powers:** `^`, `**`, and superscripts. **Multiplication:** `*`, `·`, `×`.
- **No implicit multiplication:** `2x` raises and says to write `2*x`.
- **Equations and conditions:** `=` means equality (`equal_to`); `<`, `≤`,
  `≠`, and the rest give conditions.
- `parse(text, hold=True)` keeps the expression exactly as written.
- `3 + 4*I` is exact, both in math text and in Python with `from verin import I`.
- Unicode such as `ℝ` and `≤` is understood. `characters(group=None, *,
  search=None)` (approved 2026-12-12) shows every special character the parser
  accepts, with its name, LaTeX command, and meaning, built from the parser's
  own table.
- LaTeX input: pending.

### Character catalogue

`characters(group=None, *, search=None)`
returns a list of `Character` records and prints as a table. Each record has
`.character`, `.name`, `.latex`, `.meaning` and `.group`.

```python
from verin import characters

print(characters("relations", search="equal"))
```

Groups come from the meanings in the parser table: `operators`, `relations`,
`letters`, `names`, `superscripts`, `subscripts`, `accents`, `primes`. The group
must match exactly; a misspelling raises with the closest suggestion.
`search` matches case-insensitive text in the name, LaTeX or meaning. The
same generated Rust and C call returns the five text fields per row.

## Decorations

Symbols, functions, and operators take
`decorations=Decorations(...)` for accents and side scripts:

```python
x_hat = Symbol("x", decorations=Decorations(over="hat"))
A = Symbol("A", decorations=Decorations(under=("line", "line")))
c14 = Symbol("C", decorations=Decorations(left_superscript="14", left_subscript="6"))
```

- **Decorations are part of identity:** x̂ and x are different symbols; the
  name registry keys on name plus decorations.
- **Decorations never carry meaning.** A dot doesn't make a time derivative,
  an arrow doesn't make a vector, and the number of underlines means nothing
  to Verin. Meaning comes from domains and definitions. Showing derivatives
  in Newton's dot notation is a separate printing option.
- Fields: `over=` (`"hat"`, `"bar"`, `"tilde"`, `"dot"`, `"double_dot"`,
  `"arrow"`, `"check"`, `"breve"`, `"ring"`), `under=` (`"line"`, `"tilde"`,
  `"dot"`), `left_superscript=`, `left_subscript=`, and `primes=` (a name,
  not a derivative). `over=` and `under=` take one mark or a sequence,
  stacked from the symbol outward. Names come from a fixed list; a
  misspelling raises with a suggestion.
- Rendering: Unicode combining marks in `str`, `\hat{x}` and
  `\underline{\underline{A}}` in LaTeX, the constructor in `repr`. The parser
  reads combining marks back.

## As built (2026-12-17, details pending approval)

`verin-printing` registers `to_text`; `verin-parsing` registers `parse` and
`characters()` over its character table (`CHARACTERS`). The lexer reads every non-ASCII character only through that table.

- **One-line form:** `·` between factors, superscripts for nonnegative integer
  exponents, `√`, `∛`, `∜` for exponents 1/2, 1/3, 1/4, otherwise `x^y` with
  parentheses around anything but an atom. Products print as sign, numerator,
  `/`, denominator, so `x^-2` is `1/x²` and `-3/2·x/y` is `-3·x/(2·y)`. Sums
  print by total degree in symbols (a symbol counts one, a symbol to an
  integer power counts the power), numbers last, otherwise canonical order:
  `x² + x + 1`. Products keep canonical order. A name splits at its first
  underscore into a subscript when every character after it has a subscript
  form and it is not a Greek name (`x_1` is x₁, `x_alpha` stays). Decorations
  print as combining marks after the base, then primes, then the subscript;
  left scripts come first (`¹⁴₆C`). Registered `Reals`, `Complexes`,
  `Rationals`, `Integers`, `Naturals`, and `infinity` print as `ℝ`, `ℂ`, `ℚ`,
  `ℤ`, `ℕ`, `∞`; `-∞` prints `-∞` (a negative term in sums, parenthesized
  as a factor: `x·(-∞)`), and `complex_infinity` by its name (LaTeX
  `\tilde{\infty}`; as built 2026-12-17). `¬` always parenthesizes a non-atomic operand. The
  magnitude prints `|x|`; a function whose name is words joined by an
  underscore (`real_part`) prints as written rather than with a subscript.
- **Code form:** relations are methods (`equal_to`, `not_equal_to`,
  `less_than`, `less_than_or_equal_to`, `greater_than`,
  `greater_than_or_equal_to`, `element_of`), `&`, `|`, `~` for and, or, not,
  `.implies(...)`, `Condition.true`, `Tuple(...)`, `hold(...)`; a guarded
  value is a chain of `.assume(c)`, one per condition. An expression made only
  of numbers starts with `Integer(n)` so Python never computes it with ints.
  `x**Rational(1, 2)`, not `sqrt(x)` (the elementary-functions `Sqrt` is a
  different function). The complex parts other than `abs(x)` are methods:
  `x.conjugate()`, `x.real_part()`, `x.imaginary_part()`, `x.sign()`,
  `x.phase()`.
- **Parsing:** a bare name resolves to a registered function first (a
  constant such as `pi` is called, any other function is its value), then an
  existing symbol whatever its domain, then a new symbol. `name(...)` with no
  space is a call; a symbol called this way is applied. Guards need two
  spaces before their parenthesis, as printed. `a < b < c` is
  `a < b ∧ b < c`. `|x|` is the magnitude `abs(x)`. `==`, `=>`, `=<`, `&`, `|`, `~`, decimals, a power right
  after a root (`√x²`), and two values in a row raise with what to write.
  `hold=True` holds every number and name; generic canonical forms (sorting,
  flattening) still apply, so `y + x` held prints `x + y`.
- **Derivatives of undefined functions (2026-12-17, proposed):** a call of
  the head `derivative_of(f, i)` prints `f′(t)` (`″`, `‴`, `⁗`, then
  repeated `′`) when the call has one argument and every derivative is
  along it, and `∂₁f(x, y)` otherwise (outermost derivative first:
  `∂₂∂₁f(x, y)`); LaTeX `f'(t)`, `f^{(4)}(t)`, `\partial_{1} f(x, y)`; the
  code form `derivative_of(f, 1)(t)`; the head alone keeps its call form
  `derivative_of(f, 1)`. Parsing reads `f′(t)` as the derivative of an
  existing `f` when no symbol is named `f′` (a declared name wins, and with
  several primes the longest existing name), and `∂ᵢ` before an existing
  function's name; `∂` without a subscript raises.
- **Series (2026-12-17, proposed):** a series value prints its terms, most
  significant first, then `O(...)`, with the approach after the remainder
  when the remainder alone does not place the expansion
  (`log(x) + x + O(x², x → 0⁺)`, `1 + 1/x + O(1/x², x → ∞)`); `O(...)` as a
  whole term of the whole expression parses back to the series (`→` is in
  the character table). See [series expansions](series.md).
- **Lexical functions and anonymous operators:** `(t ↦ t + 1)` and
  `Operator((f ↦ f))` read back as values. Tight calls on a parenthesized
  function, such as `(t ↦ t + 1)(2)`, use lexical binding; parentheses on a
  scalar still require an explicit multiplication sign. The exact code form
  preserves holds inside lexical bodies.
- **Not round-tripping (known):** holds are transparent in the one-line form
  by the [holding contract](construction-and-conditions.md#holding-evaluation-approved-2026-12-16).
  Rounded one-line numeric displays are also for reading, not reconstruction.
  Other exceptions include fresh symbols (`_1`), names that are not identifiers
  or that equal a registered function's name, named operators, applications
  with arbitrary scalar heads, and left scripts with characters that have no
  super- or subscript form.

### Pretty layout and notebook display

`to_text("pretty")` returns a Unicode terminal layout, and `print("pretty")`
prints that same layout without changing the value. It aligns operators on
baselines, stacks numerator over denominator, raises exponents, draws radical
bars, and lays out matrix columns and piecewise cases. Unevaluated integrals show
the differential; a limit's approach appears below `lim`. Width is measured in
terminal cells rather than bytes: a combining accent takes no column and a wide
character takes two. `to_text("pretty_ascii")` and `print("pretty_ascii")`
explicitly use ASCII for the same layout. Widths include the full ASCII
spellings (for example `alpha_1`); characters without an ASCII spelling are
printed as `\u{hex}`. Neither 2-D form has a parser. Discrete sums and products
print their bound expressions. Definite integrals
have no corresponding expression shape in the engine yet.

`to_latex()` is source without display delimiters. The bundled registry's heads
have explicit LaTeX spellings, with applied layouts for forms such as matrices,
intervals, complex rectangles, and piecewise values. Declared names and their
decorations retain their named notation. In marimo a bare expression is displayed
as typeset math; Jupyter can use the same LaTeX via its standard rich display.
Neither notebook protocol changes the plain, parseable forms or requires a
notebook package to be installed alongside Verin.

### Examples by binding

For a fraction, keep the one-line form for a round trip and choose pretty only
for reading:

```python
from verin import Expression

e = Expression.parse("x/2")
assert Expression.parse(str(e)) == e
assert e.print("pretty") is e  # x, a horizontal rule, and 2 on separate lines
```

This runs in the [Python binding tests](../../tests/python/test_binding.py).
For a standalone Python round trip without predeclared names, use
`exec(e.to_python(), names)` as described [below](#standalone-python-source).

In Rust, with a workspace context `ctx`, the typed calls take generated options:

```rust
use verin::{ParseOptions, ParsingOperations, PrintingOperations, ToTextForm, ToTextOptions};

let e = ctx.parse("x/2", ParseOptions::default())?;
let line = ctx.to_text(e, ToTextOptions::default())?;
assert_eq!(ctx.parse(&line, ParseOptions::default())?, e);
let options = ToTextOptions { form: Some(ToTextForm::Pretty), ..Default::default() };
assert_eq!(ctx.to_text(e, options)?, "x\n─\n2");
```

This runs in the [typed Rust tests](../../crates/verin/tests/verin/printing.rs).

In C, the same workspace context owns both handles. Pass the returned byte
length directly to the parser; free each owned text result after using it.
This example uses the `CHECK` helper in the
[compiled C program](../../crates/c/tests/c/program.c):

```c
verin_expression original, rebuilt;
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
CHECK(text != NULL && strcmp(text, "x\n─\n2") == 0);
verin_text_free(text);
```

### Standalone Python source

`to_python()` is generated from the printing declaration. Unlike `repr`,
it declares the symbols it uses (including decorations and domains) and
looks up registered heads itself. The script avoids collisions with the
original symbol names, which need not be Python identifiers. Values with
no approved Python constructor, such as fresh symbols identified by an
invocation, use embedded data in the standard Verin save format. The script
has no dependencies other than Python and Verin, and needs no sidecar file.

Lexical lambdas print with readable names, as in `(t ↦ t³ - t - 1)`
inside `root((t ↦ t³ - t - 1), 0)`. The parser binds these names at their
lexical depth and still reads the older slot notation. When a binder has
no caller-supplied name, printers pick an unused one without creating a
symbol in the workspace.

## Unusual names in exact output (approved 2026-12-19)

When a lexical value (`t ↦ …`) contains a symbol whose name would be misread in math
text (a registered head such as `cos`, a non-identifier such as `net mass`, or a
fresh symbol), `repr` does not reparse its math text. It uses the existing
single-expression data decoder to preserve the symbol definitions and scopes,
without adding a public Python constructor for lambdas or a math escape syntax.
`str` keeps the readable form. For standalone source use `to_python()`.
