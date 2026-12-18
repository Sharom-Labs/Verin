"""The Python suite runs with the disk cache off (cache tests turn it on in
a temporary folder), whatever runs it."""

import os

os.environ.setdefault("VERIN_CACHE", "off")
