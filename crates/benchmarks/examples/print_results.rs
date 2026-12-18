//! Prints workloads' results and the expectation to store for them:
//! `cargo run --release -p verin-benchmarks --example print_results -- ID...`.

fn main() {
    for id in std::env::args().skip(1) {
        let program = verin_benchmarks::programs::program(&id).expect("no such program");
        let execution = verin_benchmarks::session::execute(program).expect("the program failed");
        let expected = verin_benchmark_harness::definitions::Expected::of(&execution.result);
        println!("{id}\n{}\n{}\n", execution.result, expected.to_json());
    }
}
