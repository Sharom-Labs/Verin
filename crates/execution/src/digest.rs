//! SHA-256 (FIPS 180-4), for identities that stand alone.
//!
//! Everywhere else a hash only chooses where to look, and contents decide
//! whether two things are equal. Where the contents are not at hand to
//! compare (the identity of a build, or of the call a fresh symbol came
//! from), a digest must be one for which nobody knows two inputs with the
//! same value. Here because this is the one crate all the others may use.

const ROUND: [u32; 64] = [
    0x428a_2f98,
    0x7137_4491,
    0xb5c0_fbcf,
    0xe9b5_dba5,
    0x3956_c25b,
    0x59f1_11f1,
    0x923f_82a4,
    0xab1c_5ed5,
    0xd807_aa98,
    0x1283_5b01,
    0x2431_85be,
    0x550c_7dc3,
    0x72be_5d74,
    0x80de_b1fe,
    0x9bdc_06a7,
    0xc19b_f174,
    0xe49b_69c1,
    0xefbe_4786,
    0x0fc1_9dc6,
    0x240c_a1cc,
    0x2de9_2c6f,
    0x4a74_84aa,
    0x5cb0_a9dc,
    0x76f9_88da,
    0x983e_5152,
    0xa831_c66d,
    0xb003_27c8,
    0xbf59_7fc7,
    0xc6e0_0bf3,
    0xd5a7_9147,
    0x06ca_6351,
    0x1429_2967,
    0x27b7_0a85,
    0x2e1b_2138,
    0x4d2c_6dfc,
    0x5338_0d13,
    0x650a_7354,
    0x766a_0abb,
    0x81c2_c92e,
    0x9272_2c85,
    0xa2bf_e8a1,
    0xa81a_664b,
    0xc24b_8b70,
    0xc76c_51a3,
    0xd192_e819,
    0xd699_0624,
    0xf40e_3585,
    0x106a_a070,
    0x19a4_c116,
    0x1e37_6c08,
    0x2748_774c,
    0x34b0_bcb5,
    0x391c_0cb3,
    0x4ed8_aa4a,
    0x5b9c_ca4f,
    0x682e_6ff3,
    0x748f_82ee,
    0x78a5_636f,
    0x84c8_7814,
    0x8cc7_0208,
    0x90be_fffa,
    0xa450_6ceb,
    0xbef9_a3f7,
    0xc671_78f2,
];

/// A SHA-256 computation in progress.
#[derive(Clone, Debug)]
pub struct Sha256 {
    state: [u32; 8],
    block: [u8; 64],
    /// Bytes waiting in `block`, always fewer than 64.
    waiting: usize,
    length: u64,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256 {
            state: [
                0x6a09_e667,
                0xbb67_ae85,
                0x3c6e_f372,
                0xa54f_f53a,
                0x510e_527f,
                0x9b05_688c,
                0x1f83_d9ab,
                0x5be0_cd19,
            ],
            block: [0; 64],
            waiting: 0,
            length: 0,
        }
    }
}

impl Sha256 {
    pub fn new() -> Sha256 {
        Sha256::default()
    }

    /// Adds bytes as they are. Parts of varying length need their length
    /// added too, or different parts can give the same bytes.
    pub fn update(&mut self, mut bytes: &[u8]) {
        self.length = self.length.wrapping_add(bytes.len() as u64);
        if self.waiting > 0 {
            let taken = bytes.len().min(64 - self.waiting);
            self.block[self.waiting..self.waiting + taken].copy_from_slice(&bytes[..taken]);
            self.waiting += taken;
            bytes = &bytes[taken..];
            if self.waiting < 64 {
                return;
            }
            compress(&mut self.state, &self.block);
            self.waiting = 0;
        }
        let (blocks, rest) = bytes.as_chunks::<64>();
        for block in blocks {
            compress(&mut self.state, block);
        }
        self.block[..rest.len()].copy_from_slice(rest);
        self.waiting = rest.len();
    }

    pub fn finish(mut self) -> [u8; 32] {
        let bits = self.length.wrapping_mul(8);
        self.block[self.waiting] = 0x80;
        self.block[self.waiting + 1..].fill(0);
        if self.waiting >= 56 {
            compress(&mut self.state, &self.block);
            self.block = [0; 64];
        }
        self.block[56..].copy_from_slice(&bits.to_be_bytes());
        compress(&mut self.state, &self.block);
        let mut digest = [0; 32];
        for (bytes, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(self.state) {
            *bytes = word.to_be_bytes();
        }
        digest
    }

    /// The first half of the digest, as a number: 128 bits, so that two
    /// inputs with the same value would take about 2^64 tries to find.
    pub fn finish_u128(self) -> u128 {
        let digest = self.finish();
        digest[..16]
            .iter()
            .fold(0, |value, &byte| (value << 8) | u128::from(byte))
    }
}

fn compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut words = [0u32; 64];
    for (word, bytes) in words.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    for i in 16..64 {
        let (early, late) = (words[i - 15], words[i - 2]);
        let first = early.rotate_right(7) ^ early.rotate_right(18) ^ (early >> 3);
        let second = late.rotate_right(17) ^ late.rotate_right(19) ^ (late >> 10);
        words[i] = words[i - 16]
            .wrapping_add(first)
            .wrapping_add(words[i - 7])
            .wrapping_add(second);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    // Each round renames the eight values by one place, so after eight rounds
    // every value has its own name again and none had to be moved.
    let (constants, _) = ROUND.as_chunks::<8>();
    let (words, _) = words.as_chunks::<8>();
    for (constant, word) in constants.iter().zip(words) {
        let added: [u32; 8] = std::array::from_fn(|i| constant[i].wrapping_add(word[i]));
        round(a, b, c, &mut d, e, f, g, &mut h, added[0]);
        round(h, a, b, &mut c, d, e, f, &mut g, added[1]);
        round(g, h, a, &mut b, c, d, e, &mut f, added[2]);
        round(f, g, h, &mut a, b, c, d, &mut e, added[3]);
        round(e, f, g, &mut h, a, b, c, &mut d, added[4]);
        round(d, e, f, &mut g, h, a, b, &mut c, added[5]);
        round(c, d, e, &mut f, g, h, a, &mut b, added[6]);
        round(b, c, d, &mut e, f, g, h, &mut a, added[7]);
    }
    for (old, new) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *old = old.wrapping_add(new);
    }
}

/// One round, with the constant and the word of the round already added.
#[inline(always)]
#[expect(clippy::too_many_arguments, reason = "the eight values of the state")]
fn round(a: u32, b: u32, c: u32, d: &mut u32, e: u32, f: u32, g: u32, h: &mut u32, added: u32) {
    let mixed = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
    let choice = ((f ^ g) & e) ^ g;
    let first = h
        .wrapping_add(mixed)
        .wrapping_add(choice)
        .wrapping_add(added);
    let mixed = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
    let majority = (a & b) | ((a | b) & c);
    *d = d.wrapping_add(first);
    *h = first.wrapping_add(mixed).wrapping_add(majority);
}
