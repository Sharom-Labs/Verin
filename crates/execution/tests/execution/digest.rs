use verin_execution::Sha256;

fn hexadecimal(digest: [u8; 32]) -> String {
    digest.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn split_digest(input: &[u8], split: usize) -> String {
    let mut digest = Sha256::new();
    digest.update(&input[..split]);
    digest.update(&input[split..]);
    hexadecimal(digest.finish())
}

const FOUR_BLOCKS: [u8; 200] = [b'a'; 200];
const FOUR_BLOCKS_DIGEST: &str = "c2a908d98f5df987ade41b5fce213067efbcc21ef2240212a41e54b5e7c28ae5";

#[test]
fn digests_of_several_blocks_are_the_published_ones() {
    for split in [0, 1, 63, 64, 65, 127, 128, 129, 192, 200] {
        assert_eq!(split_digest(&FOUR_BLOCKS, split), FOUR_BLOCKS_DIGEST);
    }
}

#[test]
#[ignore = "slow: every split of four blocks"]
fn digests_of_several_blocks_are_the_published_ones_at_every_split() {
    for split in 0..=FOUR_BLOCKS.len() {
        assert_eq!(split_digest(&FOUR_BLOCKS, split), FOUR_BLOCKS_DIGEST);
    }
}

fn digests_at_every_split(rows: &[(Vec<u8>, &str)]) {
    // The examples of FIPS 180-4, and lengths around the padding.
    for (input, expected) in rows {
        for split in 0..=input.len() {
            assert_eq!(split_digest(input, split), *expected);
        }
    }
}

#[test]
fn digests_of_short_inputs_are_the_published_ones_at_every_split() {
    digests_at_every_split(&[
        (
            Vec::new(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc".to_vec(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            vec![b'a'; 55],
            "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318",
        ),
    ]);
}

#[test]
fn digests_around_the_padding_are_the_published_ones_at_every_split() {
    digests_at_every_split(&[
        (
            vec![b'a'; 56],
            "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a",
        ),
        (
            vec![b'a'; 63],
            "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34",
        ),
    ]);
}

#[test]
fn the_digest_of_a_full_block_is_the_published_one_at_every_split() {
    digests_at_every_split(&[(
        vec![b'a'; 64],
        "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb",
    )]);
}
