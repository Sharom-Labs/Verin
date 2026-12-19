# Third-party notices for the OSR rule data

`integration/integration.osr.txt` is derived from `integration.osr.json` as
exported by OSR-Lean, the Lean library of OpenSymbolicRules (the repository,
commit and the file's SHA-256 are in its header), converted to Verin's
compact form by `just osr-import`: the rules certified in some domain, with
the fields Verin uses (ids, priorities, variables, independence constraints,
patterns, replacements, conditions, and verification records).
`integration/integration.fractional_powers.txt` lists, from the same export's
`integration.fractional_powers.json`, the certified proofs under the
extension `fractional_powers/1`. The rules derive from Rubi (Rule-based
integration) by Albert D. Rich. Both works are under the MIT license; their
notices follow.

`trigonometry/trigonometry.osr.txt` and `algebra/algebra.osr.txt` are
compact extracts from the same-named `v1/*.osr.json` rule sets at
OpenSymbolicRules/Trigonometry and OpenSymbolicRules/Algebra. Each header
pins its source commit and digest. The three OpenSymbolicRules rule sets
share the following MIT notice.

## OpenSymbolicRules

```
MIT License

Copyright (c) 2026 Sébastien Celles

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

## Rubi

```
MIT License

Copyright (c) 2018 Rule-Based-Integration Organization

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
