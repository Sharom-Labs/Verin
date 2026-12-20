use std::env;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn gmp_path(variable: &str) -> PathBuf {
    let pkg_config = env::var_os("PKG_CONFIG").unwrap_or_else(|| "pkg-config".into());
    let output = Command::new(pkg_config)
        .args(["--variable", variable, "gmp"])
        .output()
        .expect("the gmp feature needs pkg-config and the shared GMP development library");
    let path = String::from_utf8(output.stdout).expect("pkg-config paths must be UTF-8");
    assert!(
        output.status.success() && !path.trim().is_empty(),
        "the gmp feature needs the shared GMP development library; set PKG_CONFIG_PATH or omit the feature"
    );
    PathBuf::from(path.trim())
}

fn main() {
    println!("cargo:rustc-check-cfg=cfg(verin_gmp)");
    if env::var_os("CARGO_FEATURE_GMP").is_none() {
        return;
    }
    let os = env::var("CARGO_CFG_TARGET_OS").unwrap();
    if !matches!(os.as_str(), "macos" | "linux")
        || env::var("CARGO_CFG_TARGET_POINTER_WIDTH").as_deref() != Ok("64")
        || env::var("CARGO_CFG_TARGET_ENDIAN").as_deref() != Ok("little")
        || env::var_os("HOST") != env::var_os("TARGET")
    {
        return;
    }
    for key in [
        "PKG_CONFIG",
        "PKG_CONFIG_PATH",
        "PKG_CONFIG_LIBDIR",
        "PKG_CONFIG_SYSROOT_DIR",
        "CC",
    ] {
        println!("cargo:rerun-if-env-changed={key}");
    }
    let include = gmp_path("includedir");
    let lib = gmp_path("libdir");
    let shared = lib.join(if os == "macos" {
        "libgmp.dylib"
    } else {
        "libgmp.so"
    });
    assert!(
        shared.is_file(),
        "the gmp feature requires a shared GMP library: {}",
        shared.display()
    );
    println!("cargo:rerun-if-changed={}", include.join("gmp.h").display());
    println!("cargo:rerun-if-changed={}", shared.display());
    println!("cargo:rerun-if-changed=build.rs");

    let compiler = env::var_os("CC").unwrap_or_else(|| "cc".into());
    let mut probe = Command::new(compiler)
        .args(["-x", "c", "-std=c11", "-Werror", "-fsyntax-only", "-I"])
        .arg(include)
        .arg("-")
        .stdin(Stdio::piped())
        .spawn()
        .expect("the gmp feature needs a C compiler to check the GMP header ABI");
    probe.stdin.take().unwrap().write_all(br#"
#include <stdint.h>
#include <gmp.h>
_Static_assert(GMP_LIMB_BITS == 64 && GMP_NAIL_BITS == 0, "GMP needs 64-bit limbs without nail bits");
_Static_assert(sizeof(mp_limb_t) == sizeof(uint64_t) && _Alignof(mp_limb_t) == _Alignof(uint64_t), "incompatible limb ABI");
_Static_assert(sizeof(mp_size_t) == sizeof(long) && (mp_size_t)-1 < 0, "incompatible size ABI");
"#).expect("write GMP ABI probe");
    assert!(
        probe.wait().expect("wait for GMP ABI probe").success(),
        "GMP header ABI check failed"
    );
    println!("cargo:rustc-link-search=native={}", lib.display());
    println!("cargo:rustc-link-lib=dylib=gmp");
    println!("cargo:rustc-cfg=verin_gmp");
}
