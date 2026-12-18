"""The input-symbol help table is searchable and uses the parser's meanings."""

import pytest

from verin import E, I, Character, Expression, Integer, InvalidArgument, characters, pi, sqrt


@pytest.mark.parametrize(
    "query, glyph, group",
    [
        ("MuLtIpLy", "·", "operators"),
        (r"\NEQ", "≠", "relations"),
        ("GREEK SMALL LETTER PI", "π", "letters"),
    ],
)
def test_searches_meaning_latex_and_name(query, glyph, group):
    entries = characters(group, search=query)
    assert isinstance(entries, list)
    assert all(isinstance(entry, Character) and entry.group == group for entry in entries)
    assert any(entry.character == glyph for entry in entries)


def test_can_discover_and_paste_a_character_from_the_table(capsys):
    entries = characters("operators", search="middle dot")
    [entry] = entries
    assert Expression.parse(f"2{entry.character}3") == Integer(6)
    print(entries)
    header, row = capsys.readouterr().out.splitlines()
    assert header.split() == ["Character", "Name", "LaTeX", "Meaning", "Group"]
    assert row.split()[0] == entry.character
    assert entry.name in row and entry.latex in row and entry.meaning in row


def test_catalogue_covers_each_group_and_suggests_without_accepting_typos():
    assert {entry.group for entry in characters()} == {
        "operators", "relations", "letters", "names", "superscripts", "subscripts", "accents", "primes"
    }
    assert characters(search="no such mathematical glyph") == []
    with pytest.raises(InvalidArgument, match='did you mean "superscripts"'):
        characters("superscprits")


@pytest.mark.parametrize(
    "query, spelling, value",
    [("greek small letter pi", "π", pi), ("script small e", "ℯ", E),
     ("double-struck italic small i", "ⅈ", I), ("square root", "√", sqrt(2))],
)
def test_elementary_characters_read_as_the_public_values(query, spelling, value):
    entry = next(entry for entry in characters(search=query) if entry.character == spelling)
    text = f"{entry.character}2" if spelling == "√" else entry.character
    assert Expression.parse(text) == value
    assert Expression.parse(str(value)) == value
