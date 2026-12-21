"""Condition decisions and generated eager/lazy method pairs."""

from functools import partial, update_wrapper

from verin import _verin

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
        self._unary_name = None

    @classmethod
    def deferred_by_default(cls, function):
        # Both forms publish the same deferred invocation. Keep one function
        # object and expose it under both names.
        return cls(function)._deferred(function)

    @classmethod
    def unary_deferred(cls, name):
        """A default-deferred unary operation can bind its native entry directly."""
        def decorate(function):
            operation = cls.deferred_by_default(function)
            operation._unary_name = name
            return operation
        return decorate

    def _deferred(self, lazy):
        self.lazy = lazy
        return self

    def __get__(self, instance, owner):
        if instance is None:
            return self
        if self._unary_name is not None:
            bound = _BoundUnaryDeferred(_verin._defer_unary, self._unary_name, instance)
            bound._operation = self
            return bound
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


class _BoundUnaryDeferred(partial):
    """Use partial's vectorcall without dropping the public bound metadata."""

    __slots__ = ("_operation",)

    @property
    def lazy(self):
        return self._operation.lazy.__get__(self.args[1])

    @property
    def __wrapped__(self):
        return self._operation._eager.__get__(self.args[1])

    @property
    def __doc__(self):
        return self._operation.__doc__

    def __getattr__(self, name):
        return getattr(self.__wrapped__, name)
