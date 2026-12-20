"""Presentation of incomplete values for Python and notebook frontends."""

from __future__ import annotations

from dataclasses import dataclass
from html import escape
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from verin import Expression


@dataclass(frozen=True, slots=True)
class Attempt:
    """An algorithm's search outcome, not a derivation step."""

    method: str
    outcome: str
    reason: str


@dataclass(frozen=True, slots=True)
class _IncompletePart:
    part: Expression
    reason: str
    hint: str
    attempts: tuple[Attempt, ...] = ()

    @classmethod
    def _from_row(cls, part, reason, hint, attempts=()):
        return cls(part, reason, hint, tuple(Attempt(*record) for record in attempts))


def _notes(parts: list[_IncompletePart]) -> str:
    if not parts:
        return ""
    notes = "".join(
        f"<li><code>{escape(str(entry.part))}</code> "
        f"({escape(entry.reason)}).</li>"
        for entry in parts
    )
    return f"<div><strong>Incomplete</strong><ul>{notes}</ul></div>"


def _expression_html(expression: Expression) -> str | None:
    notes = _notes(expression.incomplete_parts())
    # Let notebook frontends use the existing LaTeX display for complete values.
    return f"<code>{escape(str(expression))}</code>{notes}" if notes else None


def _expression_markdown(expression: Expression) -> str:
    latex = expression._repr_latex_()
    notes = _notes(expression.incomplete_parts())
    return f"{latex}\n\n{notes}" if notes else latex
