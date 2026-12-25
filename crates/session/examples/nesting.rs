//! One public expression probe. Run in a separate, resource-limited process.
#[path = "../tests/session/nesting.rs"]
mod nesting;
use nesting::probe;

fn main() {
    let a: Vec<_> = std::env::args().collect();
    let worker = a[4] == "worker";
    let run = move || {
        let n = a[3].parse().unwrap();
        let work = || probe(&a[1], &a[2], n);
        #[cfg(any(target_os = "macos", target_os = "linux"))]
        let result = if std::env::var_os("VERIN_MEASURE_STACK").is_some() {
            let (result, used) = verin_execution::measure_stack(work);
            eprintln!("stack={used}");
            result
        } else {
            work()
        };
        #[cfg(not(any(target_os = "macos", target_os = "linux")))]
        let result = work();
        if let Err(e) = result {
            eprintln!("error: {e}");
            std::process::exit(2);
        }
    };
    if worker {
        std::thread::spawn(run).join().unwrap();
    } else {
        run();
    }
}
