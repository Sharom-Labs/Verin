# Verin

Verin is a native-first computer algebra system with a Rust core, Python and C
interfaces, and Lean certificates for supported operations.

Version 0.0.1 is an early preview. The API, the certificate formats, and the
set of supported operations will change between releases without notice; there
is no stability promise yet.

Depend on this crate, `verin`. The other `verin-*` crates are internal parts
of Verin, published only because this crate needs them; their interfaces may
change in any release.

```rust
use std::sync::Arc;

use verin::*;

let workspace = Workspace::new(verin::registry());
let run = Run::unlimited();
workspace.run(Arc::new(Settings::default()), &run, |ctx| {
    let x = ctx.symbol("x", SymbolOptions::default())?;
    ctx.simplify(x, SimplifyOptions::default())
})?;
```

Source, design documents, and issues: <https://github.com/Sharom-Labs/Verin>.

Licensed under any one of MIT, Apache-2.0, or BSD-3-Clause, at your choice.
