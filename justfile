# Routine commands. Recipes longer than three lines call a script in just/.

check:
    cargo check --workspace --all-targets

test:
    cargo test --workspace

fmt:
    cargo fmt --all

lint:
    cargo clippy --workspace --all-targets -- -D warnings

# Write the API and bindings from the declarations (--check: fail if out of date)
generate *arguments:
    cargo run --quiet --package cedar-generate -- {{arguments}}
