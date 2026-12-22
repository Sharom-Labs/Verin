"""Python protocol adapters for operations shared with Rust and C."""

from verin import _verin


def _install_coordinates(coordinates, vector, expression):
    ordinary_vector = vector.__new__

    def unpack(chart):
        return iter(_verin.call("coordinates_unpack", chart))

    def construct(cls, *components, frame=None, budget=None):
        if components and isinstance(components[0], coordinates):
            if len(components) != 2 or frame is not None:
                raise TypeError("use Vector(X, components); X already specifies the frame")
            chart, entries = components
            return _verin.call("coordinate_vector", chart, entries, budget=budget)
        return ordinary_vector(cls, *components, frame=frame, budget=budget)

    from verin._predicates import _WithLazy

    ordinary_jacobian = expression.jacobian

    @_WithLazy
    def jacobian(value, variables=None, *, budget=None):
        if variables is None or isinstance(variables, coordinates):
            return _verin.call("coordinate_jacobian", value, variables, budget=budget)
        return ordinary_jacobian(value, variables, budget=budget)

    jacobian._deferred(ordinary_jacobian.lazy)
    expression.jacobian = jacobian
    coordinates.__iter__ = unpack
    vector.__new__ = staticmethod(construct)
