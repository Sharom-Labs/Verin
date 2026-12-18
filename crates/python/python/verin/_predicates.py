"""Condition decisions and generated eager/lazy method pairs."""

from functools import update_wrapper

from verin.errors import UsageError


class _Unknown:
    __slots__ = ()

    def __bool__(self):
        raise UsageError("Unknown is not a boolean; check `answer is Unknown` first")

    def __repr__(self):
        return "Unknown"


Unknown = _Unknown()


def _decision(answer):
    # Legacy Truth operations such as is_linear still return None.
    return Unknown if answer is None else answer


class _WithLazy:
    def __init__(self, eager):
        update_wrapper(self, eager)
        self._eager = eager

    def _deferred(self, lazy):
        self.lazy = lazy
        return self

    def __get__(self, instance, owner):
        if instance is None:
            return self
        return _WithLazy(self._eager.__get__(instance, owner))._deferred(
            self.lazy.__get__(instance, owner)
        )

    def __call__(self, *args, **kwargs):
        return self._eager(*args, **kwargs)
