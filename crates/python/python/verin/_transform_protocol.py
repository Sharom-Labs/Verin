"""Container and reflected-operator adaptation for shared transform operations."""

from collections.abc import Iterable

from verin import _verin


def install(transform, rigid):
    multiply = transform.__mul__

    def apply(self, other):
        kind = type(other)
        if kind in (list, tuple, set):
            values = _verin.call("transform_apply_collection", self, list(other))
            return kind(values)
        if isinstance(other, transform):
            return multiply(self, other)
        if hasattr(other, "__array_ufunc__"):
            raise TypeError("numeric arrays require T.numeric_function, which is not implemented yet")
        if isinstance(other, Iterable):
            raise TypeError("use map(T, items) or a comprehension for other containers")
        return multiply(self, other)

    def reflected(self, other):
        raise TypeError(
            "Verin applies transforms on the left: write T * value. "
            "A row-vector chain v * A * B becomes B * A * v"
        )

    transform.__mul__ = apply
    transform.__rmul__ = reflected
    transform.__array_ufunc__ = None

    translation = rigid.__dict__["translation"]

    class Translation:
        def __get__(self, instance, owner=None):
            if instance is None:
                return self
            return translation.__get__(instance, owner)

        def __set__(self, instance, value):
            raise AttributeError("translation is read-only")

        def __call__(self, displacement, *, budget=None):
            return _verin.call("rigid_transform_translation_only", displacement, budget=budget)

    rigid.translation = Translation()
