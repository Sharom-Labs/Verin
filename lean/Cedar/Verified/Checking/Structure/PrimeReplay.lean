module
public import Cedar.Verified.Checking.Arithmetic
public import Mathlib.Data.Nat.Prime.Defs
import all Cedar.Extracted.Checking.Gaussian

@[expose] public section
namespace Cedar.Verified.Checking.Structure
open Aeneas Std Result Cedar.Verified.Returned
open cedar_checking.core.irreducible.prime

private theorem trial_division (p d : U64) (accepted : small_prime_loop p d = ok true) :
    ∀ n : ℕ, d.val ≤ n → n*n ≤ p.val → ¬ n ∣ p.val := by
  unfold small_prime_loop at accepted
  apply loopOk (small_prime_loop.body p)
    (fun D b => b = true → ∀ n : ℕ, D.val ≤ n → n*n ≤ p.val → ¬ n ∣ p.val) _ _ d true accepted rfl
  · intro c flag body yes n hn square dvd
    subst flag
    unfold small_prime_loop.body at body
    obtain ⟨m,hm,body⟩ := splitBind body
    have mul := UScalar.mul_equiv c c
    change UScalar.mul c c = ok m at hm
    rw [hm] at mul
    have eq : m.val = c.val*c.val := mul.2.1
    by_cases h : m ≤ p
    · simp only [h,ite_true] at body
      obtain ⟨r,_,body⟩ := splitBind body
      split at body
      · simp at body
      · obtain ⟨_,_,body⟩ := splitBind body
        simp at body
    · have gt : p.val < m.val := by scalar_tac
      have order := Nat.mul_le_mul hn hn
      omega
  · intro c next flag body rest yes n hn square dvd
    unfold small_prime_loop.body at body
    obtain ⟨m,hm,body⟩ := splitBind body
    by_cases h : m ≤ p
    · simp only [h,ite_true] at body
      obtain ⟨r,hr,body⟩ := splitBind body
      by_cases zero : r = 0#u64
      · simp [zero] at body
      · simp only [zero,ite_false] at body
        obtain ⟨j,hj,body⟩ := splitBind body
        have same : j = next := by simpa using body
        subst j
        have add := UScalar.add_equiv c 1#u64
        rw [hj] at add
        have step : next.val = c.val + 1 := add.2.1
        by_cases equal : c.val = n
        · have nz : c.val ≠ 0 := by
            intro e
            have cz : c = 0#u64 := UScalar.eq_of_val_eq e
            subst c
            simp [UScalar.rem, HMod.hMod] at hr
          have eq := post (UScalar.rem_spec p nz) hr
          have rzero : r.val = 0 := by rw [eq,equal]; exact Nat.mod_eq_zero_of_dvd dvd
          exact zero (UScalar.eq_of_val_eq rzero)
        · exact rest yes n (by omega) square dvd
    · simp [h] at body

/-- Successful bounded trial division proves actual primality, rather than
relying on the prime search or any pseudoprime tables. -/
theorem small_prime_sound (p : U64) (accepted : small_prime p = ok true) : p.val.Prime := by
  unfold small_prime at accepted
  by_cases low : p < 2#u64
  · simp [low] at accepted
  by_cases high : p > 1000000#u64
  · simp [low,high] at accepted
  simp only [low,high,ite_false] at accepted
  have ge : 2 ≤ p.val := by scalar_tac
  by_contra composite
  have mp := Nat.minFac_prime (show p.val ≠ 1 by omega)
  apply trial_division p 2#u64 accepted p.val.minFac mp.two_le _ p.val.minFac_dvd
  simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < p.val by omega) composite

end Cedar.Verified.Checking.Structure
