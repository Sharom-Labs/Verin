"""Presentation of incomplete values for Python and notebook frontends."""

from __future__ import annotations

from dataclasses import dataclass
from html import escape
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from verin import Expression


@dataclass(frozen=True, slots=True)
class _IncompletePart:
    part: Expression
    reason: str
    hint: str


def _expression_html(expression: Expression) -> str:
    result = f"<code>{escape(str(expression))}</code>"
    parts = expression.incomplete_parts()
    if not parts:
        return result
    notes = "".join(
        f"<li><code>{escape(str(entry.part))}</code> "
        f"({escape(entry.reason)}). {escape(entry.hint)}</li>"
        for entry in parts
    )
    return f"{result}<div><strong>Incomplete</strong><ul>{notes}</ul></div>"
