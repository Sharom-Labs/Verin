"""Saving and loading work, and the disk cache controls."""

import os
from datetime import datetime

import pytest

from cedar import (
    NameConflict,
    Reals,
    SavedWork,
    Symbol,
    Workspace,
    WorkspaceMismatch,
    cache_status,
    load,
    save,
    use_cache,
)


def test_save_captures_the_calling_scope_and_load_returns_a_mapping(tmp_path):
    def work():
        t = Symbol("t", domain=Reals)
        x = Symbol("x")
        F = (x + t) ** 2
        pair = (F, 3)
        substitution = {x: 2}
        notes = ["label", True, None, F]
        plain = 7  # not a Cedar value: ignored
        mixed = [F, 1.5]  # a float cannot be saved: skipped and reported
        report = save(tmp_path / "work.cedar")
        return report, F, t, x

    with Workspace():
        report, F, t, x = work()
    assert report.captured == ("t", "x", "F", "pair", "substitution", "notes")
    assert report.skipped == {"mixed": "contains a float"}
    assert "skipped mixed" in str(report)

    loaded = load(tmp_path / "work.cedar")
    assert isinstance(loaded, SavedWork)
    assert loaded.names == report.captured
    assert len(loaded) == 6 and "F" in loaded
    assert str(loaded["F"]) == str(F)
    assert isinstance(loaded["pair"], tuple) and loaded["pair"][1] == 3
    assert loaded["notes"][:3] == ["label", True, None]
    assert isinstance(loaded.date, datetime)
    assert loaded.engine_version
    (only,) = loaded.unpack("F")
    assert loaded.unpack("F", "pair")[0] is not None
    # Loaded into a fresh workspace: its symbols are not ours.
    with pytest.raises(WorkspaceMismatch):
        loaded["F"] + x
    [(key, value)] = loaded["substitution"].items()
    assert str(key) == "x" and value == 2
    with pytest.raises(KeyError, match="did you mean 'F'"):
        loaded["FF"]
    with pytest.raises(TypeError):
        loaded["F"] = 1


def test_labels_select_and_rename(tmp_path):
    x = Symbol("x")
    report = save(tmp_path / "one.cedar", square=x**2, include_cache=False)
    assert report.captured == ("square",)
    assert load(tmp_path / "one.cedar").names == ("square",)
    with pytest.raises(TypeError, match="float"):
        save(tmp_path / "bad.cedar", number=1.5)


def test_merging_shares_symbols_and_raises_on_a_conflict(tmp_path):
    with Workspace() as workspace:
        t = Symbol("t", domain=Reals)
        workspace.save(tmp_path / "t.cedar", value=t + 1)
        merged = load(tmp_path / "t.cedar", merge=True)
        assert merged["value"] == t + 1
    with Workspace():
        Symbol("t")  # complex here, real in the file
        with pytest.raises(NameConflict):
            load(tmp_path / "t.cedar", merge=True)
        assert str(load(tmp_path / "t.cedar")["value"]) == "t + 1"


def test_a_damaged_file_raises(tmp_path):
    x = Symbol("x")
    save(tmp_path / "x.cedar", value=x)
    data = (tmp_path / "x.cedar").read_bytes()
    (tmp_path / "x.cedar").write_bytes(data[:-2])
    with pytest.raises(ValueError):
        load(tmp_path / "x.cedar")
    with pytest.raises(FileNotFoundError):
        load(tmp_path / "missing.cedar")


@pytest.fixture
def cache_folder(tmp_path):
    saved = {name: os.environ.get(name) for name in ("CEDAR_CACHE", "CEDAR_CACHE_DIRECTORY")}
    os.environ["CEDAR_CACHE"] = "on"
    os.environ["CEDAR_CACHE_DIRECTORY"] = str(tmp_path)
    use_cache(True)
    try:
        yield tmp_path
    finally:
        for name, value in saved.items():
            if value is None:
                os.environ.pop(name, None)
            else:
                os.environ[name] = value
        use_cache(True)


def test_cache_status_explains_and_use_cache_turns_it_off(cache_folder):
    status = cache_status()
    assert status.active, status
    assert status.directory.startswith(str(cache_folder))
    use_cache(False)
    status = cache_status()
    assert not status.active
    assert "use_cache(False)" in str(status)
    os.environ["CEDAR_CACHE"] = "of"
    use_cache(True)
    status = cache_status()
    assert status.state == "unavailable"
    assert "'on' or 'off'" in status.reason
    os.environ["CEDAR_CACHE"] = "off"
    use_cache(True)
    assert cache_status().state == "off"


def test_the_suite_runs_with_the_cache_off():
    assert os.environ.get("CEDAR_CACHE") == "off"
    assert cache_status().state == "off"
