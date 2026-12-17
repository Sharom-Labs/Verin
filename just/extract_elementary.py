# /// script
# requires-python = ">=3.10"
# dependencies = []
# ///
"""Extract the real and complex elementary kernels and cached constants and link to the arithmetic model."""

import argparse
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from machine_lock import machine_lock

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "lean/Cedar/Extracted/Elementary/Model.lean"


def link(text):
    # Keep every local declaration. Arithmetic and Run are already extracted;
    # the unused kernel error payload is a type parameter, not a new axiom.
    header, dependencies = text.split("/-- [core::time::Duration]", 1)
    marker = "/-- [cedar_elementary_functions::"
    external, local = dependencies.split(marker, 1)
    if "def enclosure." in external or local.count("cedar_kernel.") != 1:
        raise ValueError("Review changed enclosure dependencies")
    header = header.replace("public import Aeneas", "public import Cedar.Extracted.Arithmetic.Model")
    local = local.replace("cedar_execution.", "cedar_arithmetic.cedar_execution.")
    local = local.replace("(_precision :", "(KernelError : Type) (_precision :")
    local = local.replace("cedar_kernel.error.Error", "KernelError")
    for path in ("dyadic.Dyadic.mantissa", "dyadic.Dyadic.exponent", "ball.Ball.midpoint", "ball.Ball.radius"):
        owner, field = path.rsplit(".", 1)
        local = local.replace(f"cedar_arithmetic.{path}", f"cedar_arithmetic.{owner}.impl.{field}")
    # Abstract over the mutexes and untrusted tuning suggestions.
    # Bind parameters at their extracted types; no oracle axiom or replacement
    # body. The proof must work for arbitrary suggestions and a valid cache.
    for name, arg in (("constants.logarithm_of_two", "cached"),
                      ("exponential.parameters", "plan"),
                      ("exponential.reduction_integer", "suggest"),
                      ("logarithm.working_scale", "logScale"),
                      ("constants.pi", "cachedPi"),
                      ("trigonometric.parameters", "trigPlan"),
                      ("trigonometric.quadrant_integer", "quadrant"),
                      ("constants.inverse_tangent_of_eighth", "eighth"),
                      ("inverse_tangent.working_scale", "atanScale")):
        full = "enclosure." + name
        pattern = rf"axiom {re.escape(full)}\s*:\s*(.*?)\n\n"
        decl = re.search(pattern, local, re.S)
        if decl is None:
            raise ValueError(f"Missing extracted boundary {full}")
        local = local[:decl.start()] + f"abbrev enclosure.{arg}Type := {decl[1]}\n\n" + local[decl.end():]
        local = local.replace(full + " ", arg + " ")
    params_by_name = {
        "exponential.point": "cached plan suggest",
        "exponential.exponential": "cached plan suggest",
        "logarithm.finish": "cached",
        "logarithm.point": "cached logScale",
        "logarithm.logarithm": "cached logScale",
        "trigonometric.point": "cachedPi trigPlan quadrant",
        "trigonometric.sine_cosine": "cachedPi trigPlan quadrant",
        "constants.pi_ball": "cachedPi",
        "complex.half_pi": "cachedPi",
        "constants.compute_inverse_tangent_of_eighth": "cachedPi",
        "inverse_tangent.reduced": "cachedPi eighth",
        "inverse_tangent.point": "cachedPi eighth",
        "inverse_tangent.inverse_tangent": "cachedPi eighth atanScale",
        "complex.argument": "cachedPi eighth atanScale",
        "complex.log_box": "cached logScale cachedPi eighth atanScale",
        "complex.hyperbolic": "cached plan suggest",
        "complex.exp_box": "cached plan suggest cachedPi trigPlan quadrant",
        "complex.compute_sine_and_cosine": "cached plan suggest cachedPi trigPlan quadrant",
    }
    # The remaining (acyclic) box kernels are emitted after their callees.
    # Thread exactly the boundary parameters required by those calls.
    order = "cached plan suggest logScale cachedPi trigPlan quadrant eighth atanScale".split()
    for match in re.finditer(r"^def enclosure\.([\w.]+)\s(.*?)(?=\n\n)", local, re.M | re.S):
        name, body = match.groups()
        if name in params_by_name:
            continue
        needs = set()
        for called in re.findall(r"enclosure\.([\w.]+)", body):
            needs.update(params_by_name.get(called, "").split())
        if needs:
            params_by_name[name] = " ".join(arg for arg in order if arg in needs)
    for name, params in params_by_name.items():
        full = "enclosure." + name
        decl = f"def {full}\n"
        if local.count(decl) != 1:
            raise ValueError(f"Missing extracted definition {full}")
        arguments = " ".join(f"({arg} : enclosure.{arg}Type)" for arg in params.split())
        local = local.replace(decl, decl + "  " + arguments + "\n")
        # Aeneas sometimes breaks a call before its first argument.
        local = re.sub(rf"(?<!def ){re.escape(full)}(?=\s)", full + " " + params, local)
    if re.search(r"^axiom\b", local, re.M):
        raise ValueError("Review unlinked elementary dependency")
    model = "-- Generated by just extract-elementary. Do not edit.\n" + header + marker + local
    return "\n".join(line.rstrip() for line in model.splitlines()).rstrip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    (ROOT / "target").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=ROOT / "target") as directory:
        work = Path(directory)
        llbc = work / "model.llbc"
        subprocess.run([
            "charon", "cargo", "--preset=aeneas",
            "--start-from=crate::enclosure::complex::constant_imaginary_unit",
            "--start-from=crate::enclosure::exponential::exponential",
            "--start-from=crate::enclosure::constants::compute_logarithm_of_two",
            "--opaque=crate::enclosure::constants::logarithm_of_two",
            "--opaque=crate::enclosure::exponential::parameters",
            "--opaque=crate::enclosure::exponential::reduction_integer",
            "--start-from=crate::enclosure::logarithm::logarithm",
            "--start-from=crate::enclosure::trigonometric::sine_cosine",
            "--start-from=crate::enclosure::constants::compute_pi",
            "--opaque=crate::enclosure::logarithm::working_scale",
            "--opaque=crate::enclosure::constants::pi",
            "--opaque=crate::enclosure::trigonometric::parameters",
            "--opaque=crate::enclosure::trigonometric::quadrant_integer",
            "--start-from=crate::enclosure::complex::exp_box",
            "--start-from=crate::enclosure::complex::log_box",
            "--start-from=crate::enclosure::complex::compute_sine_and_cosine",
            "--start-from=crate::enclosure::constants::compute_inverse_tangent_of_eighth",
            "--opaque=crate::enclosure::constants::inverse_tangent_of_eighth",
            "--opaque=crate::enclosure::inverse_tangent::working_scale",
            "--start-from=crate::enclosure::parts::sign",
            "--start-from=crate::enclosure::intervals::times_i",
            "--start-from=crate::enclosure::intervals::times_minus_i",
            "--start-from=crate::enclosure::hyperbolic::sinh_real",
            "--start-from=crate::enclosure::hyperbolic::cosh_real",
            "--start-from=crate::enclosure::hyperbolic::tanh_real",
            "--start-from=crate::enclosure::inverse_hyperbolic::arsinh_real",
            "--start-from=crate::enclosure::inverse_hyperbolic::arcosh_real",
            "--start-from=crate::enclosure::inverse_hyperbolic_tangent::real_artanh",
            "--start-from=crate::enclosure::inverse_hyperbolic_tangent::arctan_real",
            "--start-from=crate::enclosure::inverse_trigonometric::real_argument",
            "--start-from=crate::enclosure::point_angle::point_angle",
            "--start-from=crate::enclosure::square_root::square_root",
            "--start-from=crate::enclosure::inverse_hyperbolic::complex_arcosh",
            "--start-from=crate::enclosure::inverse_hyperbolic_tangent::complex_artanh",
            "--start-from=crate::enclosure::inverse_trigonometric::complex_arcsin",
            "--start-from=crate::enclosure::inverse_trigonometric::complex_arccos",
            "--start-from=crate::enclosure::hyperbolic::complex_sinh_cosh",
            "--start-from=crate::enclosure::hyperbolic::complex_tanh",
            "--start-from=crate::enclosure::inverse_hyperbolic::real_argument",
            "--dest-file", llbc,
        ], cwd=ROOT / "crates/elementary-functions", check=True)
        subprocess.run(["aeneas", "-backend", "lean", llbc, "-dest", work], check=True)
        model = link((work / OUTPUT.name).read_text(encoding="utf-8"))
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_text(encoding="utf-8") != model:
            raise SystemExit(f"Stale {OUTPUT}; run just extract-elementary")
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_text(model, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    # Aeneas takes a core for minutes: one extraction per machine at a time.
    with machine_lock("extract"):
        main()
