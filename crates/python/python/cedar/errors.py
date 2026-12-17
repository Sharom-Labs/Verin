"""The Cedar exception hierarchy (docs/design/errors.md).

Each error also inherits the matching Python built-in, so ``except
ValueError:`` keeps working. Leaf names have no "Error" suffix; branch names
keep it. The engine raises these with structured data as attributes:
``Undefined.condition``, ``NameConflict.name``, ``UnknownName.name`` and
``.suggestions``, ``InvalidArgument.parameter``, ``LimitReached.resume``.
"""


class CedarError(Exception):
    """The root of every error Cedar raises."""


class MathematicalError(CedarError, ArithmeticError):
    """The answer provably does not exist."""


class Undefined(MathematicalError, ValueError):
    """Exact division by zero, infinity minus infinity, a guard proved false,
    or a value outside a function's domain."""

    condition = None


class NoLimit(MathematicalError):
    pass


class SingularMatrix(MathematicalError):
    pass


class NotDiagonalizable(MathematicalError):
    pass


class NotFound(CedarError, NotImplementedError):
    """The engine could not find it; it may exist."""


class SolutionNotFound(NotFound):
    pass


class IntegralNotFound(NotFound):
    pass


class RewriteNotFound(NotFound):
    pass


class LimitReached(CedarError, RuntimeError):
    """A resource ran out; the computation can resume from ``.resume``."""

    resume = None


class TimeLimitReached(LimitReached, TimeoutError):
    pass


class MemoryLimitReached(LimitReached, MemoryError):
    pass


class Cancelled(LimitReached, KeyboardInterrupt):
    """The computation was cancelled, as by Ctrl-C; also a
    ``KeyboardInterrupt``, so ``except KeyboardInterrupt:`` catches it."""


class EvidenceError(CedarError, ArithmeticError):
    """The answer cannot be vouched for as asked."""


class PrecisionNotReached(EvidenceError):
    pass


class InsufficientEvidence(EvidenceError):
    pass


class UsageError(CedarError, ValueError):
    """A mistake in how something was called."""


class NameConflict(UsageError):
    name = None


class WorkspaceMismatch(UsageError):
    pass


class StaleExpression(UsageError):
    """The value is from before its workspace was restarted."""


class ShapeMismatch(UsageError):
    pass


class NotPolynomial(UsageError):
    pass


class InvalidArgument(UsageError):
    parameter = None


class UnknownName(UsageError, LookupError):
    """A misspelled name; ``.suggestions`` holds the close exact names."""

    name = None
    suggestions = ()


class InternalError(CedarError, RuntimeError):
    """A bug in Cedar."""


class ClaimRefuted(InternalError):
    """A checker proved Cedar's own answer wrong."""

    claim = None
    counterexample = None


__all__ = [name for name, value in globals().items() if isinstance(value, type)]
