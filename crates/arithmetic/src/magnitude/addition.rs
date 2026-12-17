use super::{LIMB_BASE, trim};

/// `left + right`.
pub(crate) fn add(left: &[u64], right: &[u64]) -> Vec<u64> {
    let (long, short) = if left.len() >= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    let mut result = Vec::with_capacity(long.len() + 1);
    let mut carry: u128 = 0;
    let mut index = 0;
    while index < long.len() {
        let mut sum = long[index] as u128 + carry;
        if index < short.len() {
            sum += short[index] as u128;
        }
        result.push(sum as u64);
        carry = sum >> 64;
        index += 1;
    }
    if carry != 0 {
        result.push(carry as u64);
    }
    result
}

/// `left + limb`.
pub(crate) fn add_limb(left: &[u64], limb: u64) -> Vec<u64> {
    let mut result = Vec::with_capacity(left.len() + 1);
    let mut carry: u128 = limb as u128;
    let mut index = 0;
    while index < left.len() {
        let sum = left[index] as u128 + carry;
        result.push(sum as u64);
        carry = sum >> 64;
        index += 1;
    }
    if carry != 0 {
        result.push(carry as u64);
    }
    result
}

/// `larger - smaller`; requires `larger >= smaller`.
pub(crate) fn subtract(larger: &[u64], smaller: &[u64]) -> Vec<u64> {
    let mut result = Vec::with_capacity(larger.len());
    let mut borrow: u128 = 0;
    let mut index = 0;
    while index < larger.len() {
        let mut subtrahend = borrow;
        if index < smaller.len() {
            subtrahend += smaller[index] as u128;
        }
        let minuend = larger[index] as u128;
        if minuend >= subtrahend {
            result.push((minuend - subtrahend) as u64);
            borrow = 0;
        } else {
            result.push((minuend + LIMB_BASE - subtrahend) as u64);
            borrow = 1;
        }
        index += 1;
    }
    trim(&mut result);
    result
}
