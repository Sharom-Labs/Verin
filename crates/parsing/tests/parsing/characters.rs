use cedar_parsing::{CHARACTERS, Meaning, character};

use crate::support::*;

#[test]
fn the_table_is_sorted_and_every_entry_is_found() {
    for pair in CHARACTERS.windows(2) {
        assert!(
            pair[0].character < pair[1].character,
            "{:?} before {:?}",
            pair[0],
            pair[1]
        );
    }
    for entry in CHARACTERS {
        assert_eq!(character(entry.character), Some(entry));
        assert!(!entry.name.is_empty() && !entry.latex.is_empty());
    }
    assert_eq!(character('a'), None);
}

#[test]
fn every_letter_and_reserved_character_parses() {
    with_ctx(|ctx| {
        for entry in CHARACTERS {
            match entry.meaning {
                // `π` is the registered constant `pi` here.
                Meaning::Letter(name) if ctx.registry().function(name).is_none() => {
                    assert_eq!(parse(ctx, &entry.character.to_string()), symbol(ctx, name));
                }
                Meaning::Subscript(c) => {
                    let text = format!("x{}", entry.character);
                    assert_eq!(parse(ctx, &text), symbol(ctx, &format!("x_{c}")));
                }
                _ => {}
            }
        }
        Ok(())
    });
}
