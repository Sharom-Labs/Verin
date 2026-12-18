"""Presentation for the parser's character catalogue."""

from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class Character:
    """A special character and the notation the parser gives it."""

    character: str
    name: str
    latex: str
    meaning: str
    group: str


class _CharacterTable(list[Character]):
    def __repr__(self) -> str:
        headings = ("Character", "Name", "LaTeX", "Meaning", "Group")
        rows = [
            (entry.character, entry.name, entry.latex, entry.meaning, entry.group)
            for entry in self
        ]
        widths = [max(map(len, column)) for column in zip(headings, *rows)]
        format_row = "  ".join(f"{{:<{width}}}" for width in widths)
        return "\n".join(format_row.format(*row).rstrip() for row in (headings, *rows))


def _character_table(rows: list[list[str]]) -> list[Character]:
    return _CharacterTable(Character(*row) for row in rows)
