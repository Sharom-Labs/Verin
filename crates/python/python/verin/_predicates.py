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
        return _BoundWithLazy(self, instance)

    def __call__(self, *args, **kwargs):
        return self._eager(*args, **kwargs)


class _BoundWithLazy:
    """Bind only the branch that is used; metadata stays on the function."""

    __slots__ = ("_operation", "_instance")

    def __init__(self, operation, instance):
        self._operation = operation
        self._instance = instance

    @property
    def lazy(self):
        return self._operation.lazy.__get__(self._instance)

    @property
    def __wrapped__(self):
        return self._operation._eager.__get__(self._instance)

    @property
    def __doc__(self):
        return self._operation.__doc__

    def __getattr__(self, name):
        return getattr(self.__wrapped__, name)

    def __call__(self, *args, **kwargs):
        eager = self._operation._eager
        if not args and not kwargs:
            return eager(self._instance)
        return eager(self._instance, *args, **kwargs)
