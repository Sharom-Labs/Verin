/// An exact trial-division check for the small primes used in certificates.
/// Decline larger candidates rather than trusting a search or running for
/// billions of iterations on a supplied certificate.
#[allow(clippy::manual_is_multiple_of, clippy::manual_range_contains)] // The extracted replay uses scalar remainder.
pub(crate) fn small_prime(p: u64) -> bool {
    if p < 2 || p > 1_000_000 {
        return false;
    }
    let mut d = 2;
    while d * d <= p {
        if p % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}
