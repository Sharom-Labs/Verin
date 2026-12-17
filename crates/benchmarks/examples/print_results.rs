//! Prints workloads' results and the expectation to store for them:
//! `cargo run --release -p cedar-benchmarks --example print_results -- ID...`.

fn main() {
    for id in std::env::args().skip(1) {
        let program = cedar_benchmarks::programs::program(&id).expect("no such program");
        let execution = cedar_benchmarks::session::execute(program).expect("the program failed");
        let expected = cedar_benchmark_harness::definitions::Expected::of(&execution.result);
        println!("{id}\n{}\n{}\n", execution.result, expected.to_json());
    }
}
