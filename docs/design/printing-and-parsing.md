# Printing and parsing

Approved 2026-12-16 unless noted.

## Printing

- `str(e)`: readable one-line Unicode, `x² + π·√2 + 1/2`. Greek names print as
  letters, and underscores as subscripts (`x_1` prints as x₁).
- `repr(e)`: readable, exact Python, such as `sin(x)**2/(x + 1)`, writing
  `Rational(1, 2)` only where Python would otherwise see a float. Never
  abbreviated; `eval(repr(e)) == e` with your names in scope. Holds, guards,
  and decorations all have readable exact spellings
  (`Integer(1).assume(x.not_equal_to(0))`). A pending value is forced by
  `repr`.
- `e.to_python()`: a self-contained script, including the symbol
  declarations, that runs in a fresh session.
- `e.to_latex()`: LaTeX source.
- `e.print(form)`: prints and returns `e` unchanged, so it fits anywhere in a
  chain. Forms: the one-line form (default), `"pretty"` (2-D layout),
  `"latex"`, and `"code"`.
- marimo shows typeset math.
- Piecewise values print with `otherwise=`:
  `Piecewise((1, x.not_equal_to(0)), otherwise=0)`.
- Printing speed is a first-class performance target.

## Parsing

`Expression.parse(text)` reads math text, not Python code.

- **Round-tripping is a tested property:** `Expression.parse(str(e)) == e`, so
  the parser accepts everything `str` prints.
- **Names resolve in the workspace:** an existing symbol is reused; an unknown
  bare name becomes a new symbol with the default domain; an unknown call
  raises with a suggestion.
- **Powers:** `^`, `**`, and superscripts. **Multiplication:** `*`, `·`, `×`.
- **No implicit multiplication:** `2x` raises and says to write `2*x`.
- **Equations and conditions:** `=` means equality (`equal_to`); `<`, `≤`,
  `≠`, and the rest give conditions.
- `parse(text, hold=True)` keeps the expression exactly as written.
- `3 + 4*I` is exact.
- Unicode such as `ℝ` and `≤` is understood. `characters(group=None, *,
  search=None)` (approved 2026-12-12) shows every special character the parser
  accepts, with its name, LaTeX command, and meaning, built from the parser's
  own table.
- LaTeX input: pending.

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
  to Cedar. Meaning comes from domains and definitions. Showing derivatives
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
