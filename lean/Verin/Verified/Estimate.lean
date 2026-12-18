module
public import Verin.Verified.Submul
@[expose] public section
namespace Verin.Verified

/-- D3 uses the leading three dividend digits `t * B + z` and the leading two
    divisor digits `v * B + w`. H includes the shift of the current window. -/
structure Preview (a d h t z v w : Nat) : Prop where
  positive : 0 < h
  high : 2^63 ≤ v
  vlt : v < 2^64
  wlt : w < 2^64
  zlt : z < 2^64
  alo : (t*2^64+z)*h ≤ a
  ahi : a < (t*2^64+z+1)*h
  dlo : (v*2^64+w)*h ≤ d
  dhi : d < (v*2^64+w+1)*h
  fits : a < 2^64*d

variable {a d h t z v w : Nat}

def Estimate (a d q : Nat) := q < 2^64 ∧ a < (q+1)*d ∧ q*d ≤ a+d

theorem Preview.start (p : Preview a d h t z v w) : a < (t/v+1)*d := by
  have up := Nat.div_add_mod' t v
  have small := Nat.mod_lt t (show 0 < v by have := p.high; omega)
  have less : t*2^64+z+1 ≤ (t/v+1)*(v*2^64+w) := by
    rw [Nat.mul_add (t/v+1),← Nat.mul_assoc,Nat.succ_mul]; have := p.zlt; omega
  have le := Nat.mul_le_mul_right h less
  rw [Nat.mul_assoc (t/v+1)] at le
  exact p.ahi.trans_le (le.trans (Nat.mul_le_mul_left _ p.dlo))

theorem Preview.top_bound (p : Preview a d h t z v w) : t < 2^64*v+2^64 := by
  have le := p.alo.trans_lt (p.fits.trans (Nat.mul_lt_mul_of_pos_left p.dhi (by decide)))
  rw [← Nat.mul_assoc,Nat.mul_lt_mul_right p.positive] at le
  have := p.wlt; omega

theorem Preview.too_high (p : Preview a d h t z v w) {q r : Nat} (eq : t = q*v+r)
    (test : 2^64 ≤ q ∨ r*2^64+z < q*w) : a < q*d := by
  rcases test with large|bad
  · exact p.fits.trans_le (Nat.mul_le_mul_right _ large)
  have less : t*2^64+z+1 ≤ q*(v*2^64+w) := by
    rw [Nat.mul_add q,← Nat.mul_assoc]; omega
  have le := Nat.mul_le_mul_right h less
  rw [Nat.mul_assoc q] at le
  exact p.ahi.trans_le (le.trans (Nat.mul_le_mul_left _ p.dlo))

theorem Preview.accept (p : Preview a d h t z v w) {q r : Nat} (eq : t = q*v+r)
    (up : a < (q+1)*d) (small : q < 2^64) (test : q*w ≤ r*2^64+z) : Estimate a d q := by
  refine ⟨small,up,?_⟩
  have less : q*(v*2^64+w+1) ≤ (t*2^64+z)+(v*2^64+w) := by
    rw [Nat.mul_add q,Nat.mul_add q,← Nat.mul_assoc]; have := p.high; omega
  have le := Nat.mul_le_mul_right h less
  rw [Nat.mul_assoc q,Nat.add_mul (t*2^64+z)] at le
  exact (Nat.mul_le_mul_left q p.dhi.le).trans (le.trans (Nat.add_le_add p.alo p.dlo))

theorem Preview.carry (p : Preview a d h t z v w) {q r : Nat} (eq : t = q*v+r)
    (up : a < (q+1)*d) (large : 2^64 ≤ r) : Estimate a d q := by
  have small : q < 2^64 := by
    by_contra! he
    have := Nat.mul_le_mul_right v he
    have := p.top_bound; omega
  apply p.accept eq up small
  have := Nat.mul_le_mul small.le p.wlt.le; omega

/-- Two decrements suffice: the second addition of the normalized top
    word always triggers the carry exit. -/
theorem Preview.corrections (p : Preview a d h t z v w) {q r : Nat} (eq : t = q*v+r)
    (small : r < 2^64) : t/v ≤ q+1 := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (show 0 < v by have := p.high; omega),
      Nat.succ_mul,Nat.succ_mul]; have := p.high; omega

end Verin.Verified
