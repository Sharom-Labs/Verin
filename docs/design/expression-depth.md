# Bounding expression depth

Verin refuses an expression with a path longer than 72 edges. A leaf has
height zero. Every new node gets one plus the maximum child height, not the
sum: a wide sum and repeated use of a shared expression do not use up depth.
Symbol domains and operands of deferred calls count too. The store checks
before publication, including the quiet construction path and nodes restored
from disk. The error identifies the nesting limit. A rejected parent leaves
its children valid. Children are handles, so releasing the arena does not
recursively drop the expression tree.

Text needs a check **before** the first node exists. Recursive descent has a
separate budget of 32 active levels, including right-associative operators,
prefixes and groups. The lexer stops at excessive delimiter or implication depth rather than
allocating the entire token stream first. Saved containers and encoded lists
are owned trees, not handles; the storage and value codecs bound nesting at
64 levels so that decoding cannot create a tree unsafe to release.

A limit covers all consumers, including infallible comparison. Converting
only selected visitors to explicit work lists would still leave other
recursive paths exposed. Growing the stack at individual calls would have
the same coverage problem and would not bound heap use. On a default Rust
worker, 64 alternating sum/function layers already overflowed during parsing
and printing. Each such layer adds two edges; 72 edges still admit the
71-edge shared graphs used for exact operation counts. The limits leave headroom for callers; they are not a guarantee
for an arbitrarily small host stack or unbounded recursion in a callback.

The store keeps one byte of height per record. On insertion it inspects
immediate dependencies only; existing handles need no traversal. Across 122
ordinary kernel, parsing and printing tests with instruction counters, the
first comparison measured +0.75% median and +0.43% in total.
