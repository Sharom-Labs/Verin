module
public import Verin.Verified.Matrix
@[expose] public section
open Aeneas Std Result WP verin_arithmetic integer
namespace Verin.Verified.Lehmer

theorem bounded {A B S u v x y a b c d : Int} (h : State A B S u v x y a b c d) :
    a.natAbs ≤ 2^63 ∧ b.natAbs ≤ 2^63 ∧ c.natAbs ≤ 2^63 ∧ d.natAbs ≤ 2^63 ∧
    0 ≤ x ∧ x ≤ 2^63 ∧ 0 ≤ y ∧ y ≤ 2^63 := by
  have := h.signs; have := h.endpoints; omega

set_option maxHeartbeats 800000 in
theorem matrix_loop (A B S u v : Int) (x y : I128) (tails : Tails A B S u v)
    (small : x.val < 2^63) (le : 0 ≤ y.val ∧ y.val ≤ x.val)
    (ex : A = x.val*S+u) (ey : B = y.val*S+v) :
    gcd.lehmer_step_loop x y 1#i128 0#i128 0#i128 1#i128 ⦃ p => ∃ i j : Int,
      State A B S u v i j p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val ⦄ := by
  unfold gcd.lehmer_step_loop
  apply loop.spec_decr_nat (fun (_,j,_,_,c,d) => (j.val+c.val).toNat + (j.val+d.val).toNat)
    (fun (i,j,a,b,c,d) => State A B S u v i.val j.val a.val b.val c.val d.val)
  · rintro ⟨i,j,a,b,c,d⟩ h
    have bd := bounded h
    have endpoints := h.endpoints
    simp only [gcd.lehmer_step_loop.body]
    step as ⟨r,hr⟩
    split
    · simp only [spec_ok]; exact ⟨_,_,h⟩
    step as ⟨s,hs⟩
    split
    · simp only [spec_ok]; exact ⟨_,_,h⟩
    step as ⟨m,hm⟩
    split
    · simp only [spec_ok]; exact ⟨_,_,h⟩
    step as ⟨n,hn⟩
    split
    · simp only [spec_ok]; exact ⟨_,_,h⟩
    step as ⟨q,hq⟩
    step as ⟨q',hq'⟩
    split
    · simp only [spec_ok]; exact ⟨_,_,h⟩
    have qe : q.val = q'.val := by scalar_tac
    rw [hm,hr] at hq
    rw [hn,hs,← qe] at hq'
    have next := advance h tails (by scalar_tac) (by scalar_tac) hq hq'
    have bn := bounded next
    have ci : I128.min ≤ q.val*c.val ∧ q.val*c.val ≤ I128.max := by rw [I128.min_eq,I128.max_eq]; omega
    have di : I128.min ≤ q.val*d.val ∧ q.val*d.val ≤ I128.max := by rw [I128.min_eq,I128.max_eq]; omega
    have ji : I128.min ≤ q.val*j.val ∧ q.val*j.val ≤ I128.max := by rw [I128.min_eq,I128.max_eq]; omega
    step as ⟨t,ht⟩
    step as ⟨c',hc'⟩ <;> try (first | rw [I128.min_eq]; omega | rw [I128.max_eq]; omega | omega)
    step as ⟨u',hu'⟩
    step as ⟨d',hd'⟩ <;> try (first | rw [I128.min_eq]; omega | rw [I128.max_eq]; omega | omega)
    step as ⟨z,hz⟩
    step as ⟨j',hj'⟩
    rw [hc',ht,hd',hu',hj',hz]
    have left := quotient_range (by omega) (show 0 < j.val+c.val by scalar_tac) hq
    have right := quotient_range (by omega) (show 0 < j.val+d.val by scalar_tac) hq'
    rw [Int.mul_add] at left right
    exact ⟨next,by omega⟩
  · exact start tails small le ex ey

end Verin.Verified.Lehmer
