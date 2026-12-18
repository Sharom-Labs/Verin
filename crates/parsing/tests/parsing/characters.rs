use verin_parsing::{CHARACTERS, Meaning, character};

use crate::support::*;

#[test]
fn the_table_is_sorted_and_every_entry_is_found() {
    let _test = verin_test_support::start();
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

fn greek_letters_parse_as_their_names(capitals: bool) {
    with_ctx(|ctx| {
        for entry in CHARACTERS {
            // `π` is the registered constant `pi` here.
            if let Meaning::Letter(name) = entry.meaning
                && entry.character.is_uppercase() == capitals
                && ctx.registry().function(name).is_none()
            {
                assert_eq!(parse(ctx, &entry.character.to_string()), symbol(ctx, name));
            }
        }
        Ok(())
    });
}

#[test]
fn every_small_greek_letter_parses_as_its_name() {
    greek_letters_parse_as_their_names(false);
}

#[test]
fn every_capital_greek_letter_parses_as_its_name() {
    greek_letters_parse_as_their_names(true);
}

#[test]
fn every_subscript_parses_into_the_name() {
    with_ctx(|ctx| {
        for entry in CHARACTERS {
            if let Meaning::Subscript(c) = entry.meaning {
                let text = format!("x{}", entry.character);
                assert_eq!(parse(ctx, &text), symbol(ctx, &format!("x_{c}")));
            }
        }
        Ok(())
    });
}
