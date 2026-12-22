"""Check a clean installation loads its bundled library and does exact arithmetic."""

import ctypes
import importlib.metadata
import re
import sys
from pathlib import Path

from verin import Integer, Rational


def loaded_libraries():
    if sys.platform == "darwin":
        dyld = ctypes.CDLL(None)
        dyld._dyld_image_count.restype = ctypes.c_uint32
        dyld._dyld_get_image_name.argtypes = [ctypes.c_uint32]
        dyld._dyld_get_image_name.restype = ctypes.c_char_p
        for i in range(dyld._dyld_image_count()):
            yield Path(dyld._dyld_get_image_name(i).decode()).resolve()
    else:
        for row in Path("/proc/self/maps").read_text().splitlines():
            parts = row.split(maxsplit=5)
            if len(parts) == 6 and parts[-1].startswith("/"):
                yield Path(parts[-1]).resolve()


pattern = re.compile(r"libgmp(?:-[0-9a-f]+)?(?:\.so(?:\.\d+)*|(?:\.\d+)*\.dylib)\Z")
distribution = importlib.metadata.distribution("verin")
[bundled] = [distribution.locate_file(p).resolve() for p in distribution.files if pattern.fullmatch(p.name)]
assert {p for p in loaded_libraries() if pattern.fullmatch(p.name)} == {bundled}, bundled

a = (1 << 8300) + 123
b = -((1 << 8200) - 3)
# At this size operators can return compact exact expressions; equality alone
# compares structure, so materialize before checking the arithmetic.
assert (Integer(a) * Integer(b)).evaluate() == Integer(a * b)
assert (Integer(a * b) / Integer(b)).evaluate() == Rational(a, 1)
print("Exact wide arithmetic with bundled GMP passed")
