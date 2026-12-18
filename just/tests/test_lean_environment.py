"""Tooling shares artifacts without overriding a cache-free build."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lean_environment import artifact_cache


class LeanEnvironmentTests(unittest.TestCase):
    def test_checkout_environments_share_restorable_artifacts(self):
        first = artifact_cache({"VERIN_LEAN_PROJECT": "first"})
        second = artifact_cache({"VERIN_LEAN_PROJECT": "second"})
        self.assertEqual(first["LAKE_CACHE_DIR"], second["LAKE_CACHE_DIR"])
        self.assertEqual(first["LAKE_ARTIFACT_CACHE"], "true")
        self.assertEqual(second["LAKE_RESTORE_ARTIFACTS"], "true")

    def test_explicit_cache_free_environment_stays_cache_free(self):
        options = {"LAKE_ARTIFACT_CACHE": "false", "LAKE_CACHE_DIR": ""}
        self.assertEqual(artifact_cache(options)["LAKE_ARTIFACT_CACHE"], "false")
        self.assertEqual(artifact_cache(options)["LAKE_CACHE_DIR"], "")
