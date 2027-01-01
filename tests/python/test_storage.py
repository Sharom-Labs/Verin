"""Saving and loading work, and the disk cache controls."""

import os
from datetime import datetime

import pytest

from verin import (
    Integer,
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
        plain = 7  # not a Verin value: ignored
        mixed = [F, 1.5]  # a float cannot be saved: skipped and reported
        report = save(tmp_path / "work.verin")
        return report, F, t, x

    with Workspace():
        report, F, t, x = work()
    assert report.captured == ("t", "x", "F", "pair", "substitution", "notes")
    assert report.skipped == {"mixed": "contains a float"}
    assert "skipped mixed" in str(report)

    loaded = load(tmp_path / "work.verin")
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
    report = save(tmp_path / "one.verin", square=x**2, include_cache=False)
    assert report.captured == ("square",)
    assert load(tmp_path / "one.verin").names == ("square",)
    with pytest.raises(TypeError, match="float"):
        save(tmp_path / "bad.verin", number=1.5)


def test_merging_shares_symbols_and_raises_on_a_conflict(tmp_path):
    with Workspace() as workspace:
        t = Symbol("t", domain=Reals)
        workspace.save(tmp_path / "t.verin", value=t + 1)
        merged = load(tmp_path / "t.verin", merge=True)
        assert merged["value"] == t + 1
    with Workspace():
        Symbol("t")  # complex here, real in the file
        with pytest.raises(NameConflict):
            load(tmp_path / "t.verin", merge=True)
        assert str(load(tmp_path / "t.verin")["value"]) == "t + 1"



def test_unlabelled_symbol_declarations_survive_save_and_merge(tmp_path):
    path = tmp_path / "registry.work"
    with Workspace():
        Symbol("unlabelled_real", domain=Reals)
        save(path, value=Integer(42), include_cache=False)
    with Workspace():
        assert load(path, merge=True).names == ("value",)
        with pytest.raises(NameConflict):
            Symbol("unlabelled_real")
    with Workspace():
        Symbol("unlabelled_real")
        with pytest.raises(NameConflict):
            load(path, merge=True)


def test_a_damaged_file_raises(tmp_path):
    x = Symbol("x")
    save(tmp_path / "x.verin", value=x)
    data = (tmp_path / "x.verin").read_bytes()
    (tmp_path / "x.verin").write_bytes(data[:-2])
    with pytest.raises(ValueError):
        load(tmp_path / "x.verin")
    with pytest.raises(FileNotFoundError):
        load(tmp_path / "missing.verin")


@pytest.fixture
def cache_folder(tmp_path):
    saved = {name: os.environ.get(name) for name in ("VERIN_CACHE", "VERIN_CACHE_DIRECTORY")}
    os.environ["VERIN_CACHE"] = "on"
    os.environ["VERIN_CACHE_DIRECTORY"] = str(tmp_path)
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
    os.environ["VERIN_CACHE"] = "of"
    use_cache(True)
    status = cache_status()
    assert status.state == "unavailable"
    assert "'on' or 'off'" in status.reason
    os.environ["VERIN_CACHE"] = "off"
    use_cache(True)
    assert cache_status().state == "off"


def test_the_suite_runs_with_the_cache_off():
    assert os.environ.get("VERIN_CACHE") == "off"
    assert cache_status().state == "off"


def test_default_deferred_observations_agree_after_save(tmp_path):
    from verin import Matrix, exp, PolynomialRing, Rationals
    m = Matrix([[1, 1], [0, 1]])
    x = Symbol("x")
    ring, t = PolynomialRing("x", coefficient_domain=Rationals)
    answers = [(x+1).expand(), m.inverse(), m.det(), m**3,
               exp(Matrix([[0, 1], [0, 0]])), m.adjugate(), m.cofactor_matrix()]
    path = tmp_path / "pending.verin"
    save(path, values=answers, polynomial=ring(x+3), include_cache=False)
    restored = load(path)
    for pending, read in zip(answers, restored["values"], strict=True):
        eager = pending.evaluate()
        assert pending == eager and hash(pending) == hash(eager)
        assert not read.is_deferred and str(read) == str(eager)
    assert str(restored["polynomial"](4)) == str((t+3)(4))


@pytest.mark.parametrize("protocol", [0, 5])
def test_pickle_loads_a_deferred_expression_into_the_current_workspace(protocol):
    import pickle

    with Workspace():
        t = Symbol("pickle_t", domain=Reals)
        result = (t + 1).expand.lazy()
        payload = pickle.dumps((t, result), protocol=protocol)
        assert not result.is_deferred
    with Workspace():
        restored, restored_result = pickle.loads(payload)
        t = Symbol("pickle_t", domain=Reals)
        assert restored == t and restored_result == t + 1
    with Workspace():
        Symbol("pickle_t")
        with pytest.raises(NameConflict):
            pickle.loads(payload)


def test_deep_container_is_refused_before_writing(tmp_path):
    value = Integer(1)
    for _ in range(257):
        value = [value]
    path = tmp_path / "nested.verin"
    with pytest.raises(TypeError, match="nest too deeply"):
        save(path, nested=value)
    assert not path.exists()


def test_saved_lists_at_the_original_depth_limit_round_trip(tmp_path):
    value = Integer(7)
    for _ in range(256):
        value = [value]
    path = tmp_path / "deep.verin"
    save(path, deep=value)
    restored = load(path, merge=True)["deep"]
    for _ in range(256):
        (restored,) = restored
    assert restored == Integer(7)


def test_a_cyclic_container_does_not_replace_saved_work(tmp_path):
    path = tmp_path / "cycle.verin"
    save(path, original=Integer(7))
    loop = []
    loop.append(loop)
    with pytest.raises(TypeError, match="nest too deeply"):
        save(path, cycle=loop)
    assert load(path, merge=True)["original"] == Integer(7)


def test_integers_past_the_decimal_length_limit_load(tmp_path):
    huge = 10**5000 + 7

    def work():
        pair = (Integer(1), huge, -huge)
        save(tmp_path / "huge.verin")

    with Workspace():
        work()
    assert load(tmp_path / "huge.verin")["pair"][1:] == (huge, -huge)
