//! Primitive encodings: unsigned LEB128 variable-length integers, byte
//! strings with a length prefix, and arbitrary-precision integers.

use verin_arithmetic::Integer;
use verin_kernel::Error;

use super::invalid;

#[derive(Default)]
pub(crate) struct Encoder {
    pub(crate) bytes: Vec<u8>,
}

impl Encoder {
    pub(crate) fn byte(&mut self, value: u8) {
        self.bytes.push(value);
    }

    /// Unsigned LEB128: seven bits per byte, low bits first, high bit set
    /// on every byte but the last. Always the shortest form.
    pub(crate) fn unsigned(&mut self, mut value: u64) {
        loop {
            let low = (value & 0x7f) as u8;
            value >>= 7;
            if value == 0 {
                self.bytes.push(low);
                return;
            }
            self.bytes.push(low | 0x80);
        }
    }

    pub(crate) fn length(&mut self, value: usize) {
        self.unsigned(value as u64);
    }

    pub(crate) fn text(&mut self, value: &str) {
        self.length(value.len());
        self.bytes.extend_from_slice(value.as_bytes());
    }

    pub(crate) fn optional_text(&mut self, value: Option<&str>) {
        match value {
            None => self.byte(0),
            Some(text) => {
                self.byte(1);
                self.text(text);
            }
        }
    }

    /// Sign byte (0 nonnegative, 1 negative), limb count, then the
    /// magnitude's 64-bit limbs, least significant first, little-endian.
    /// Zero has no limbs.
    pub(crate) fn integer(&mut self, value: &Integer) {
        self.byte(u8::from(value.is_negative()));
        let limbs = value.magnitude_limbs();
        let used = limbs
            .iter()
            .rposition(|&limb| limb != 0)
            .map_or(0, |last| last + 1);
        self.length(used);
        for limb in &limbs[..used] {
            self.bytes.extend_from_slice(&limb.to_le_bytes());
        }
    }
}

pub(crate) struct Decoder<'b> {
    bytes: &'b [u8],
    position: usize,
}

fn truncated() -> Error {
    invalid("these bytes end in the middle of a value")
}

impl<'b> Decoder<'b> {
    pub(crate) fn new(bytes: &'b [u8]) -> Decoder<'b> {
        Decoder { bytes, position: 0 }
    }

    pub(crate) fn finish(&self) -> Result<(), Error> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err(invalid("these bytes continue past the end of the value"))
        }
    }

    fn take(&mut self, count: usize) -> Result<&'b [u8], Error> {
        let end = self.position.checked_add(count).ok_or_else(truncated)?;
        let slice = self.bytes.get(self.position..end).ok_or_else(truncated)?;
        self.position = end;
        Ok(slice)
    }

    pub(crate) fn take_slice(&mut self, count: usize) -> Result<&'b [u8], Error> {
        self.take(count)
    }

    pub(crate) fn byte(&mut self) -> Result<u8, Error> {
        Ok(self.take(1)?[0])
    }

    pub(crate) fn unsigned(&mut self) -> Result<u64, Error> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            let bits = u64::from(byte & 0x7f);
            if shift == 63 && bits > 1 {
                break;
            }
            value |= bits << shift;
            if byte & 0x80 == 0 {
                if byte == 0 && shift > 0 {
                    return Err(invalid(
                        "a variable-length integer is not in its shortest form",
                    ));
                }
                return Ok(value);
            }
        }
        Err(invalid("a variable-length integer is too large"))
    }

    /// A count of bytes or of items, each of which takes at least one byte:
    /// larger than the bytes left, it is refused before anything is
    /// allocated for it.
    pub(crate) fn length(&mut self) -> Result<usize, Error> {
        let value = self.unsigned()?;
        usize::try_from(value)
            .ok()
            .filter(|&value| value <= self.bytes.len() - self.position)
            .ok_or_else(|| invalid("a length is larger than the input"))
    }

    pub(crate) fn text(&mut self) -> Result<String, Error> {
        let length = self.length()?;
        String::from_utf8(self.take(length)?.to_vec())
            .map_err(|_| invalid("a string is not valid UTF-8"))
    }

    pub(crate) fn optional_text(&mut self) -> Result<Option<String>, Error> {
        match self.byte()? {
            0 => Ok(None),
            1 => Ok(Some(self.text()?)),
            _ => Err(invalid("an optional string has an invalid marker")),
        }
    }

    pub(crate) fn fixed<const N: usize>(&mut self) -> Result<[u8; N], Error> {
        let mut out = [0; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }

    pub(crate) fn integer(&mut self) -> Result<Integer, Error> {
        let negative = match self.byte()? {
            0 => false,
            1 => true,
            _ => return Err(invalid("an integer has an invalid sign byte")),
        };
        let count = self.length()?;
        let mut limbs = Vec::with_capacity(count.min(self.bytes.len() / 8));
        for _ in 0..count {
            limbs.push(u64::from_le_bytes(self.fixed()?));
        }
        if limbs.last() == Some(&0) || (negative && limbs.is_empty()) {
            return Err(invalid("an integer is not in its shortest form"));
        }
        Ok(Integer::from_sign_and_limbs(negative, limbs))
    }
}
