import json
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from python_wheels import normalize_sbom_references, published_target, verify_wheel


class TestPublishedWheels(unittest.TestCase):
    def test_portable_wheel_is_not_publishable_for_a_gmp_target(self):
        with tempfile.TemporaryDirectory() as directory:
            for platform in ("manylinux_2_28_aarch64", "macosx_11_0_arm64"):
                with self.subTest(platform=platform):
                    wheel = Path(directory) / f"verin-0.0.1-cp311-abi3-{platform}.whl"
                    with zipfile.ZipFile(wheel, "w") as package:
                        package.writestr("verin-0.0.1.dist-info/METADATA", "Name: verin\n")
                    self.assertTrue(published_target(wheel.name))
                    with self.assertRaisesRegex(ValueError, "bundled GMP library"):
                        verify_wheel(wheel)

    def test_wheel_with_binary_but_no_source_is_not_publishable(self):
        with tempfile.TemporaryDirectory() as directory:
            wheel = Path(directory) / "verin-0.0.1-cp311-abi3-manylinux_2_28_aarch64.whl"
            with zipfile.ZipFile(wheel, "w") as package:
                package.writestr("verin-0.0.1.dist-info/METADATA", "Name: verin\n")
                package.writestr("verin.libs/libgmp-00000000.so.10", b"\x7fELF")
            with self.assertRaisesRegex(KeyError, "gmp-source"):
                verify_wheel(wheel)

    def test_windows_can_still_publish_without_gmp(self):
        self.assertFalse(published_target("verin-0.0.1-cp311-abi3-win_amd64.whl"))

    def test_sbom_preserves_dependency_links_without_recording_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            info = root / "verin-0.0.1.dist-info"
            file = info / "sboms/verin-python.cyclonedx.json"
            file.parent.mkdir(parents=True)
            local = f"path+{root.as_uri()}/crates/python#verin-python@0.0.1"
            external = "registry+https://github.com/rust-lang/crates.io-index#pyo3@0.30.1"
            file.write_text(json.dumps({
                "components": [{"bom-ref": local}, {"bom-ref": external}],
                "dependencies": [{"ref": local, "dependsOn": [external]}],
            }), encoding="utf-8")

            normalize_sbom_references(info, root)

            text = file.read_text(encoding="utf-8")
            self.assertNotIn(root.as_uri(), text)
            sbom = json.loads(text)
            references = {c["bom-ref"] for c in sbom["components"]}
            [dependency] = sbom["dependencies"]
            self.assertEqual(references, {dependency["ref"], external})
            self.assertEqual(dependency["dependsOn"], [external])
