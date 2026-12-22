# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Build, bundle and verify a published Linux/macOS Python wheel."""

import argparse
import email.policy
import hashlib
import io
import os
import platform
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
import zipfile
from email.parser import BytesParser
from pathlib import Path, PurePosixPath

from source_stamp import source_stamp

ROOT = Path(__file__).resolve().parent.parent
GMP = "gmp-6.3.0"
ARCHIVE = f"{GMP}.tar.xz"
URL = f"https://ftp.gnu.org/gnu/gmp/{ARCHIVE}"
SHA256 = "a3c2b80201b89e68616f4ad30bc66aee4927c3ce50e33929ca819d5c43538898"
TEXTS = ("COPYING.LESSERv3", "COPYINGv3", "COPYINGv2")
NOTICE = ROOT / "crates/python/gmp/NOTICE.txt"
GMP_LICENSE = "(LGPL-3.0-or-later OR GPL-2.0-or-later)"
LIBRARY = re.compile(r"libgmp(?:-[0-9a-f]+)?(?:\.so(?:\.\d+)*|(?:\.\d+)*\.dylib)\Z")


def run(*args, cwd=ROOT, env=None) -> None:
    subprocess.run(args, cwd=cwd, env=env, check=True)


def sources(data: bytes) -> tarfile.TarFile:
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise ValueError(f"{ARCHIVE}: incorrect SHA-256")
    return tarfile.open(fileobj=io.BytesIO(data), mode="r:xz")


def metadata(data: bytes):
    return BytesParser(policy=email.policy.default).parsebytes(data)


def license_payload(archive: bytes) -> dict[str, bytes]:
    with sources(archive) as source:
        return {f"gmp/{name}": source.extractfile(f"{GMP}/{name}").read() for name in TEXTS} | {
            "gmp/NOTICE.txt": NOTICE.read_bytes(),
        }


def published_target(filename: str) -> bool:
    platforms = filename.removesuffix(".whl").rsplit("-", 1)[-1].split(".")
    return any(p.startswith(("linux_", "manylinux", "musllinux", "macosx_")) for p in platforms)


def verify_wheel(wheel: Path) -> None:
    with zipfile.ZipFile(wheel) as package:
        members = package.namelist()
        # Publish only distributable tags, not the native Linux wheel before repair.
        tag = wheel.stem.rsplit("-", 1)[-1]
        if tag.startswith("linux_"):
            raise ValueError(f"{wheel.name}: wheel has not been repaired for manylinux")
        libraries = [name for name in members if LIBRARY.fullmatch(PurePosixPath(name).name)]
        if len(libraries) != 1:
            raise ValueError(f"{wheel.name}: expected exactly one bundled GMP library")
        [library] = libraries
        # Check the library's binary format in addition to its filename.
        with package.open(library) as file:
            magic = file.read(4)
        if "linux" in tag:
            valid_library = ".so" in library and magic == b"\x7fELF"
        else:
            valid_library = library.endswith(".dylib") and magic == b"\xcf\xfa\xed\xfe"
        if not valid_library:
            raise ValueError(f"{wheel.name}: incompatible bundled GMP library")
        [info] = [name.removesuffix("/METADATA") for name in members if name.endswith(".dist-info/METADATA")]
        archive = package.read(f"{info}/gmp-source/{ARCHIVE}")
        meta = metadata(package.read(f"{info}/METADATA"))
        if GMP_LICENSE not in meta.get("License-Expression", ""):
            raise ValueError(f"{wheel.name}: missing GMP license expression")
        for name, content in license_payload(archive).items():
            if name not in meta.get_all("License-File", []) or package.read(f"{info}/licenses/{name}") != content:
                raise ValueError(f"{wheel.name}: missing or incorrect GMP license file {name}")


def normalize_sbom_references(info: Path, workspace: Path) -> None:
    # Cargo uses absolute file URLs as package IDs for workspace members.
    # Keep each repository-relative ID and all links to it in the SBOM.
    prefix = f"path+{workspace.as_uri()}/"
    for file in (info / "sboms").glob("*.cyclonedx.json"):
        data = file.read_text(encoding="utf-8")
        if prefix in data:
            file.write_text(data.replace(prefix, "cargo-workspace:"), encoding="utf-8")


def repack_wheel(wheel: Path, archive: bytes, work: Path, out: Path) -> Path:
    unpacked = work / "unpacked"
    run(sys.executable, "-m", "wheel", "unpack", "--dest", unpacked, wheel)
    [tree] = unpacked.iterdir()
    [info] = tree.glob("*.dist-info")
    normalize_sbom_references(info, ROOT)
    meta_path = info / "METADATA"
    meta = metadata(meta_path.read_bytes())
    expression = meta["License-Expression"]
    if expression is None or tuple(map(int, meta["Metadata-Version"].split("."))) < (2, 4):
        raise ValueError("published wheels need PEP 639 metadata from maturin")
    meta.replace_header("License-Expression", f"({expression}) AND {GMP_LICENSE}")
    for name, content in license_payload(archive).items():
        file = info / "licenses" / name
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_bytes(content)
        meta["License-File"] = name
    meta_path.write_bytes(meta.as_bytes(policy=email.policy.default.clone(max_line_length=0)))
    source = info / "gmp-source"
    source.mkdir()
    (source / ARCHIVE).write_bytes(archive)
    out.mkdir(parents=True, exist_ok=True)
    run(sys.executable, "-m", "wheel", "pack", "--dest-dir", out, tree)
    result = out / wheel.name
    verify_wheel(result)
    return result


def smoke(wheel: Path, work: Path) -> None:
    # A clean installation after the build prefix has been removed must
    # actually load GMP from its own wheel, not from a runner's system paths.
    env = {k: v for k, v in os.environ.items()
           if k not in {"LD_LIBRARY_PATH", "LD_PRELOAD"} and not k.startswith("DYLD_")}
    # Exercise the linked arithmetic even if this machine has a warm disk cache.
    env["VERIN_CACHE"] = "off"
    venv = work / "venv"
    run(sys.executable, "-I", "-m", "venv", venv, cwd=work, env=env)
    python = venv / "bin/python"
    run(python, "-I", "-m", "pip", "--disable-pip-version-check", "install", "--no-index", "--no-deps",
        wheel, cwd=work, env=env)
    run(python, "-I", ROOT / "just/python_wheel_smoke.py", cwd=work, env=env)


def build(out: Path, archive_path: Path | None, jobs: int) -> None:
    if sys.platform not in {"linux", "darwin"} or platform.machine().lower() not in {"aarch64", "arm64", "x86_64"}:
        raise ValueError("published GMP wheels require native aarch64 or x86-64 Linux/macOS")
    if sys.byteorder != "little":
        raise ValueError("GMP wheels require little-endian targets")
    if archive_path is not None:
        archive = archive_path.read_bytes()
    else:
        with urllib.request.urlopen(URL, timeout=60) as response:
            archive = response.read()
    with tempfile.TemporaryDirectory(prefix="verin-wheel-") as directory:
        work = Path(directory)
        with sources(archive) as source:
            source.extractall(work, filter="data")
        prefix = work / "gmp"
        env = {**os.environ, "CFLAGS": "-O2 -g0", "CARGO_BUILD_JOBS": str(jobs)}
        configure = [f"--prefix={prefix}", "--enable-shared", "--disable-static", "--disable-cxx"]
        if platform.machine().lower() == "x86_64":
            configure.append("--enable-fat")  # use runtime CPU selection, not the builder's ISA
        if sys.platform == "darwin":
            env["MACOSX_DEPLOYMENT_TARGET"] = "11.0"
        gmp = work / GMP
        run(gmp / "configure", *configure, cwd=gmp, env=env)
        run("make", "-j", str(jobs), cwd=gmp, env=env)
        run("make", "install", cwd=gmp, env=env)
        env["PKG_CONFIG_PATH"] = str(prefix / "lib/pkgconfig")
        env["VERIN_PYTHON_SOURCE_STAMP"] = source_stamp()
        # Keep absolute checkout/toolchain paths out of published artifacts.
        remap = [f"--remap-path-prefix={ROOT}=.", f"--remap-path-prefix={Path.home()}=/build"]
        env["CARGO_ENCODED_RUSTFLAGS"] = "\x1f".join(remap)
        raw = work / "raw"
        audited = work / "audited"
        if sys.platform == "linux":
            env["LD_LIBRARY_PATH"] = str(prefix / "lib")
            raw = audited
            repair = ["--compatibility", "manylinux_2_28", "--auditwheel", "repair"]
        else:
            repair = ["--auditwheel", "skip"]  # repair Mach-O dependencies with delocate below
        run("maturin", "build", "--locked", "--release", "--strip", "--features", "gmp",
            "--manifest-path", "crates/python/Cargo.toml", "--interpreter", sys.executable, "--out", raw,
            *repair, env=env)
        if sys.platform == "darwin":
            [wheel] = raw.glob("*.whl")
            run("delocate-wheel", "--require-archs", platform.machine(), "-w", audited, wheel, env=env)
        [wheel] = audited.glob("*.whl")
        shutil.rmtree(prefix)
        final = repack_wheel(wheel, archive, work, work / "final")
        smoke(final, work)
        out.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(final, out / final.name)
        print(out / final.name)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    build_parser = sub.add_parser("build")
    build_parser.add_argument("--out", type=Path, default=ROOT / "target/published-wheels")
    build_parser.add_argument("--source", type=Path, help=f"local copy of the pinned {ARCHIVE}")
    build_parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    check = sub.add_parser("check")
    check.add_argument("wheels", type=Path, nargs="+")
    args = parser.parse_args()
    if args.command == "build":
        build(args.out, args.source, args.jobs)
    else:
        for wheel in args.wheels:
            if wheel.suffix == ".whl" and published_target(wheel.name):
                verify_wheel(wheel)
                print(f"GMP bundle checked: {wheel.name}")


if __name__ == "__main__":
    main()
